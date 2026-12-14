package plaintext_baseline

import (
	"fmt"
	gnet "net"
	"net/rpc"
	"os"
	"path"
)

type PlaintextReadArgs struct {
	Query string
}

type PlaintextReadReply struct {
	Data string
}

type LeaderServer struct {
	dbDirectory string
}

func NewLeaderServer(dbDirectory string) *LeaderServer {
	return &LeaderServer{
		dbDirectory: dbDirectory,
	}
}

func (s *LeaderServer) PlaintextRead(args *PlaintextReadArgs, reply *PlaintextReadReply) error {
	input_path := path.Join(s.dbDirectory, args.Query)
	raw_data, err := os.ReadFile(input_path)
	if err != nil {
		fmt.Printf("Error reading file %s: %s", input_path, err)
		reply.Data = ""
		return fmt.Errorf("Error reading file %s: %s", input_path, err)
	}
	reply.Data = string(raw_data)
	return nil
}

func StartLeaderServer(serverAddr string, dbDirectory string) error {
	server := NewLeaderServer(dbDirectory)
	rpc.Register(server)
	listener, err := gnet.Listen("tcp", serverAddr)
	if err != nil {
		return err
	}
	go rpc.Accept(listener)
	return nil
}
