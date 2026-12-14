package query

import (
	"lightweb/oram"
)

type Client struct {
	oramClient *oram.Client
}

func NewClient(urls []string) *Client {
	c := new(Client)
	c.oramClient = oram.NewClient()
	return c
}

// Given URL, generate PIR query to run with online server
// Query should be a wikipedia file title of the form title_index (e.g., Anarchism_000)
// Returns nil if url is not a wikipedia file title
func (c *Client) StartQuery(addr uint64) *oram.ReadArgs {
	return c.oramClient.PrepQuery(addr)
}

// Given PIR response from online server, assemble response
func (c *Client) FinishQuery(resp *oram.ReadReply) []byte {
	return c.oramClient.DecodeReply(resp)
}
