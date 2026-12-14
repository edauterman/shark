package params

const WebDatabaseLogN = 16

// const WebDatabaseLogN = 19
// const WebDatabaseLogN =  17
const WebDatabaseRowLen = 2048

// const WebDatabaseRowLen = 8192
// Default server addresses (all on this machine). To reach a deployment,
// pass cmd/proxy a -servers file written by scripts/web_deploy.py.
var DataServerAddrs = [5]string{"http://localhost", "http://localhost",
	"http://localhost", "http://localhost", "http://localhost"}

var MetadataServerAddrs = [3]string{"http://localhost", "http://localhost", "http://localhost"}

const MetadataServerAddr = "http://localhost"

const ServerPort = 9990
const NumShards = 5

const HashTableEntryLen = 32 + 8
const HintEntryLen = 8

const HashTableBucketSize = 192

const PortOffset = 300
