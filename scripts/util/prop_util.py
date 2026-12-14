### Natacha Crooks - 2014
### Contains utility functions related to
### dealing with property files
############################################

import json
import os
import subprocess
from pprint import pprint

## Returns property file as
## a python dictionary.
## Throws an exception if
## file does note xist and returns
## empty dict

def loadPropertyFile(pFileName):
    data = {}
    try:
        json_data = open(pFileName)
    except:
        print("File does not exist " + pFileName)
    try:
        data = json.load(json_data)
    except:
       print("Incorrect JSON Format  " + pFileName)
       raise
    if "region" in data:  # an EC2 config: add the SSH key settings
        data = dict(loadAwsKey(), **data)
    return data

## The EC2 key pair name ("keyname") and the path to its private key
## ("secret_key_path") live in one file, scripts/config/aws_key.json, and are
## added to every EC2 config (config/ec2.json, cc_config/ec2.json, ...).
AWS_KEY_FILE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                            "config", "aws_key.json")
AWS_KEY_PLACEHOLDER = "YOUR-EC2-KEY-PAIR"

def loadAwsKey():
    with open(AWS_KEY_FILE) as f:
        key = json.load(f)
    if AWS_KEY_PLACEHOLDER in key.get("keyname", "") or AWS_KEY_PLACEHOLDER in key.get("secret_key_path", ""):
        raise SystemExit("Set your EC2 key pair name (keyname) and the path to its private key "
                         "(secret_key_path) in " + AWS_KEY_FILE)
    return key

## Prints Content of Json
## property file

def printPropertyFile(pFileName):
    try:
        json_data = open(pFileName)
        data = json.loads(json_data)
        pprint(data)
        json_data.close()
    except:
        print("File does not exist")

## Generates a property file
## with corresponding file name
## from directionary
def generatePropertyFile(dic, filename):
    with open(filename,'wb') as f:
        json.dump(dic,f)

def toBool(st):
  if st == "true":
    return True
  else:
    return False

## Get GIT Revision Hash
def getGitHash(projectpath):
  currentdir = os.getcwd();
  os.chdir(projectpath)
  hash = subprocess.check_output(['git', 'rev-parse', 'HEAD'])
  os.chdir(currentdir)
  return hash
