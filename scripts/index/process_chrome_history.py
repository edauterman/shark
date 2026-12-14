import re
import sys
# Regex pattern to extract the URL
pattern = r'\|(https?://[^\|]+)\|'


if __name__ == "__main__":
    with open(sys.argv[1], "r") as fin:
        with open(sys.argv[2], "w") as fout:
            for line in fin:
                match = re.search(pattern, line)
                if match:
                    url = match.group(1)
                    fout.write(url + "\n")
                else:
                    print("No match - bad format: " + line)
