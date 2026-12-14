package oram

import (
	"fmt"
	gnet "net"
	"net/rpc"
	"sync"

	"lightweb/net"
)

type LeaderServer struct {
	lock       sync.Mutex
	leader     *Leader
	NumEntries int
}

func NewLeaderServer(network *net.Network, dbFiles []string, padded_numentries int, maxstashlen int, entrylen int, startAddr int, ret_numentries int, half_fill_stash bool) *LeaderServer {
	leader := NewLeader(dbFiles, startAddr, network, nil, ret_numentries, maxstashlen, entrylen, 0)
	fmt.Printf("Starting setup with %d entries\n", ret_numentries)
	leader.Setup()
	fmt.Printf("Finished setup\n")
	if padded_numentries > ret_numentries {
		leader.PadEntries(padded_numentries)
		fmt.Printf("Finished padding\n")
	}
	if half_fill_stash {
		leader.FillStash(maxstashlen / 2)
		fmt.Printf("Finished filling stash\n")
	}
	return &LeaderServer{
		leader:     leader,
		NumEntries: ret_numentries,
	}
}

func (s *LeaderServer) ORAMRead(args *ReadArgs, reply *ReadReply) error {
	s.lock.Lock()
	defer s.lock.Unlock()

	reply.Data0, reply.Data1 = s.leader.Query(args.Addr0, args.Addr1)
	return nil
}

func (s *LeaderServer) GetNumEntries(unused int, reply *NumEntriesReply) error {
	reply.NumEntries = s.NumEntries
	fmt.Printf("Number of entries returned: %d, numEntries: %d, entrylen: %d\n", reply.NumEntries, s.leader.numentries, s.leader.entryLen)
	return nil
}

func StartLeaderServer(serverAddr string, network *net.Network, dbFiles []string, padded_numentries int, maxstashlen int, entrylen int, startAddr int, ret_numentries int, half_fill_stash bool) error {
	server := NewLeaderServer(network, dbFiles, padded_numentries, maxstashlen, entrylen, startAddr, ret_numentries, half_fill_stash)
	rpc.Register(server)
	listener, err := gnet.Listen("tcp", serverAddr)
	if err != nil {
		return err
	}
	go rpc.Accept(listener)
	return nil
}
