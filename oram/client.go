package oram

import (
	"lightweb/mpc"
	"lightweb/rand"
	"lightweb/share"
	"lightweb/wrap"
	"math/big"
	"net/rpc"
)

type Client struct {
	prg       *rand.PRGReader
	client    *rpc.Client
	startAddr uint64
}

func NewClientTCP(addr string) (*Client, error) {
	c := NewClient()
	client, err := rpc.DialHTTP("tcp", addr)
	if err != nil {
		return nil, err
	}
	c.client = client
	return c, nil
}

func NewClient() *Client {
	return &Client{prg: rand.RandomPRG(), client: nil, startAddr: 0}
}

func (c *Client) PrepQuery(addr uint64) *ReadArgs {
	addrShare0, addrShare1 := share.Big(c.prg, big.NewInt(int64(addr+c.startAddr)), mpc.LegModulusGold)

	ct0 := wrap.Encrypt(addrShare0, 0, 1)
	ct1 := wrap.Encrypt(addrShare1, 0, 2)

	return &ReadArgs{
		Addr0: ct0,
		Addr1: ct1,
	}
}

func (c *Client) DecodeReply(reply *ReadReply) []byte {
	var data0 []share.Share
	var data1 []share.Share
	wrap.Decrypt(&data0, reply.Data0, 1, 0)
	wrap.Decrypt(&data1, reply.Data1, 2, 0)

	return share.Reconstruct([][]share.Share{data0, data1})
}

func (c *Client) Read(addr uint64) []byte {
	if c.client == nil {
		panic("Cannot call Read() on webasm client")
	}
	args := c.PrepQuery(addr)

	var reply ReadReply
	err := c.client.Call("LeaderServer.ORAMRead", args, &reply)
	if err != nil {
		panic("Error reading from leader")
	}

	return c.DecodeReply(&reply)
}

func (c *Client) Close() error {
	return c.client.Close()
}
