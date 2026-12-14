import re
import sys

# Regex pattern to match a URL
pattern = r'New URL found: https?://\S+'

if __name__ == "__main__":
    with open(sys.argv[1], "r") as fin:
        for line in fin:
            match = re.search(pattern, line)
            if match:
                url = match.group(0)
                print(url)
