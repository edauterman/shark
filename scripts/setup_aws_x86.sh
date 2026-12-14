#!/bin/bash

# Adapted from tiptoe

sudo apt-get update

wget https://go.dev/dl/go1.23.5.linux-amd64.tar.gz
sudo tar -C /usr/local -xzf go1.23.5.linux-amd64.tar.gz
echo "export PATH=\$PATH:/usr/local/go/bin" >> /home/ubuntu/.profile
source /home/ubuntu/.profile
go version

#mkdir data
#cd private-search/code/aws
#mkdir ~/.aws
#vim ~/.aws/credentials # NEED TO ENTER AWS CREDENTIALS

