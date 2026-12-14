def main():
    links = []
    with open('wiki_links.txt') as f:
        lines = f.readlines()
        print(lines)
        for line in lines:
            words = line.split()
            links.append("https://dumps.wikimedia.org/enwiki/20241020/%s" % words[0])
    print(links)
    with open('wiki_links_out.txt', 'w') as f:
        for link in links:
            print(link, file=f)
       
if __name__ == "__main__":
    main()

