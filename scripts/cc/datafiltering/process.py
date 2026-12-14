"""
This script takes as input a Common Crawl WARC file and outputs
a text file HTML of English-language pages that are at least N
words long and that do not contain certain badwords (see badwords.py).

The output file is a gzipped text file of format:

    --
    URL: <url of doc 1>
    LEN: Len of doc 1's document HTML as a base-10 int
    Document HTML of doc 1
    --
    URL: <url of doc 2>
    LEN: Len of doc 2's document HTML as a base-10 int
    Document HTML of doc 2
    ...

"""

from warcio.archiveiterator import ArchiveIterator

import os
import sys
import gzip
import traceback
import fast_langdetect

import minify_html
import nh3

import badwords
import counters
from bytecounter import ByteCounter

# Throw out documents with less than this many words
# of text.
MIN_BODY_LENGTH = 50

# Throw out documents unless we are more than 80% 
# sure that they are in English
EN_CONFIDENCE_CUTOFF = 0.8

# nh.ALLOWED_TAGS without img
ALLOWED_TAGS = {'u', 'table', 'col', 'pre', 'aside', 'i', 'bdo',
'details', 's', 'ins', 'kbd', 'dd', 'p', 'strike', 'h4', 'sub', 'header',
'acronym', 'ruby', 'thead', 'li', 'strong', 'div', 'center', 'mark',
'tt', 'bdi', 'caption', 'wbr', 'hr', 'rtc', 'code', 'ul', 'dl', 'em', 'h3',
'br', 'h1', 'tr', 'map', 'ol', 'samp', 'h2', 'a', 'cite', 'h5', 'h6', 'abbr',
'dt', 'rt', 'figcaption', 'dfn', 'blockquote', 'sup', 'th', 'tbody', 'b', 'nav',
'del', 'summary', 'q', 'colgroup', 'time', 'data', 'small', 'figure', 'td',
'article', 'rp', 'hgroup', 'footer', 'var', 'span'}



def is_foreign(body_text):
    # Run langdetect on first 1000 chars of body text
    l = fast_langdetect.detect(body_text[:1000].replace("\n",""))
    return not (l['lang'] == 'en' and l['score'] > EN_CONFIDENCE_CUTOFF)

def sanitize_html(html):
    return nh3.clean(html, tags=ALLOWED_TAGS, link_rel=None)

def compress_html(html):
    return minify_html.minify(html,
                              minify_js=True,
                              minify_css=True,
                              remove_processing_instructions=True)

def get_text(html):
    # Just strip out all tags
    return nh3.clean(html, tags=set())


def is_bad(docwords):
    for w in docwords:
        if w in badwords.BADWORDS:
            return True
    return False

# TODO: Make this check do something more clever
def is_meaningless(body_words):
    return len(body_words) < MIN_BODY_LENGTH

def get_body(cnts, record):
    cnts.bump("total")
    content_type = record.http_headers.get_header("Content-Type")
    url = record.rec_headers.get_header("WARC-Target-URI")
    html = record.content_stream().read()
    html = html.decode('utf-8', errors='ignore')
    
    sanitized_html = sanitize_html(html)
    #html = sanitize_html(html)
    body_text = get_text(sanitized_html)
    #body_text = get_text(html)
    #html = compress_html(html)

    body_words = body_text.split()
    if is_meaningless(body_words):
        cnts.bump("meaningless")
        return None
    if is_bad(body_words):
        cnts.bump("badwords")
        return None
    if is_foreign(body_text):
        cnts.bump("foreign")
        return None

    cnts.bump("good")
    return html

def get_url(record):
    if record.rec_type != "response":
        return None
    if not record.http_headers:
        return None
    return record.rec_headers.get_header("WARC-Target-URI")

def process_file(infile, outfile):
    c = counters.Counters()
    for record in ArchiveIterator(infile):
        url = get_url(record)
        if url is None: 
            c.bump("no_url")
            continue

        try:
            html = get_body(c, record)
        except Exception as e:
            sys.stderr.write(f"Error at URL {url}: {e}\n")
            traceback.print_exc()

        if html is not None:
            outfile.write("--\n")
            outfile.write("URL: %s\n" % url)
            outfile.write("LEN: %d\n" % len(html))
            c.add_doclen(len(html))

            # If you want to dump out the page HTML for
            # viewing in a browser for testing.
            suffix = hash(url) 
            with open("data/page-%d.html" % suffix, 'w') as f:
                f.write(html)
            outfile.write(html)
            outfile.write('\n')

    c.print(sys.stderr)

def process_file_with_filename(fname, outname):
    infile = ByteCounter(fname)
    try:
        infile = gzip.open(infile)
    except gzip.BadGzipFile as e:
        raise Exception("Could not open gzip file: %s" % e)

    """
    if os.path.exists(outname):
        raise Exception("Output file '%s' exists" % outname)
    """

    infile = ByteCounter(fname)
    try:
        infile = gzip.open(infile)
    except gzip.BadGzipFile as e:
        raise Exception("Could not open gzip file: %s" % e)

    try:
        outfile = gzip.open(outname, "wt")
    except gzip.BadGzipFile as e:
        raise Exception("Could not open gzip file: %s" % e)

    process_file(infile, outfile)
    infile.close()
    outfile.close()



def main():
    if len(sys.argv) != 3:
        sys.stderr.write("Usage: %s warc_filename.warc.gz outfile.txt.gz\n" % sys.argv[0])
        sys.exit(-1)

    fname = sys.argv[1]
    outname = sys.argv[2]
    process_file_with_filename(fname, outname)
    

if __name__ == "__main__":
    main()
