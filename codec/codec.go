package codec

import (
	"bytes"
	"encoding/gob"
	"errors"
	"fmt"

	//"io"
	"io/ioutil"
	"log"
	"net/http"
	"net/rpc"
	"strconv"
	"strings"
)

// TODO: Reuse the same HTTP connection over many requests

type ClientCodec struct {
	host          string
	serviceMethod string
	seq           uint64
	data          []byte

	waiter chan int
}

type ServerCodec struct {
	w   http.ResponseWriter
	req *http.Request
}

func NewClientCodec(host string) *ClientCodec {
	return &ClientCodec{
		host:   host,
		waiter: make(chan int),
	}
}

func (c *ClientCodec) WriteRequest(r *rpc.Request, param interface{}) error {
	url := fmt.Sprintf("%v/%v/%v", c.host, r.ServiceMethod, r.Seq)

	var body bytes.Buffer
	enc := gob.NewEncoder(&body)
	err := enc.Encode(param)
	if err != nil {
		return err
	}

	// Make the HTTP request
	res, err := http.DefaultClient.Post(url, "application/octet-stream", &body)
	if err != nil {
		log.Printf("POST error: %v", err)
		return err
	}

	defer res.Body.Close()

	c.serviceMethod = res.Header.Get("X-ServiceMethod")
	c.seq, err = strconv.ParseUint(res.Header.Get("X-Seq"), 10, 64)
	if err != nil {
		log.Printf("Could not parse seq #: %v", err)
		return err
	}

	// Read the response body
	c.data, err = ioutil.ReadAll(res.Body)
	if err != nil {
		log.Printf("Error copying data: %v", err)
		return err
	}

	c.waiter <- 1

	return nil
}

func (c *ClientCodec) ReadResponseHeader(r *rpc.Response) error {
	<-c.waiter
	r.ServiceMethod = c.serviceMethod
	r.Seq = c.seq

	return nil
}

func (c *ClientCodec) ReadResponseBody(reply interface{}) error {
	var err error

	if reply != nil {
		b := bytes.NewBuffer(c.data)
		dec := gob.NewDecoder(b)
		err = dec.Decode(reply)
	}

	c.serviceMethod = ""
	c.seq = 0
	c.data = make([]byte, 0)
	return err
}

func (c *ClientCodec) Close() error {
	return nil
}

func NewServerCodec(w http.ResponseWriter, hreq *http.Request) *ServerCodec {
	return &ServerCodec{w: w, req: hreq}
}

func (s *ServerCodec) ReadRequestHeader(r *rpc.Request) error {
	// Parse path
	segments := strings.FieldsFunc(s.req.URL.Path, func(c rune) bool { return c == '/' })
	if len(segments) != 2 {
		return errors.New("Request must be of form /serviceMethod/seq")
	}

	r.ServiceMethod = segments[0]

	var err error
	r.Seq, err = strconv.ParseUint(segments[1], 10, 64)

	return err
}

func (s *ServerCodec) ReadRequestBody(param interface{}) error {
	defer s.req.Body.Close()
	if param == nil {
		return nil
	}

	dec := gob.NewDecoder(s.req.Body)
	res := dec.Decode(param)
	// With this in, gets to the function but doesn't get any arguments, fails with normal web server
	/*if res == io.EOF {
	    res = nil
	}*/
	log.Println(res)
	return res
}

func (s *ServerCodec) WriteResponse(r *rpc.Response, reply interface{}) error {
	s.w.Header().Set("X-ServiceMethod", r.ServiceMethod)
	s.w.Header().Set("X-Seq", fmt.Sprintf("%v", r.Seq))
	s.w.Header().Set("Content-Type", "application/octet-stream")
	s.w.Header().Set("Access-Control-Allow-Methods", "POST, OPTIONS")
	s.w.Header().Set("Access-Control-Allow-Origin", "*")
	s.w.Header().Set("Access-Control-Allow-Headers", "*")
	s.w.Header().Set("Access-Control-Expose-Headers", "X-Seq, X-ServiceMethod")

	enc := gob.NewEncoder(s.w)
	return enc.Encode(reply)
}

func (s *ServerCodec) Close() error {
	s.req.Body.Close()
	return nil
}
