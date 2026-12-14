package net

import (
	"bytes"
	"encoding/binary"
	"encoding/gob"
	"fmt"
	"io"
	"math/big"
	"sync"
	"time"
	"unsafe"

	"crypto/tls"
	"lightweb/share"
)

type Network struct {
	myIdx     int
	senders   [][]io.Writer
	receivers [][]io.Reader
	sendLocks [][]sync.Mutex
	recvLocks [][]sync.Mutex
	bytesSent [][]int64
}

type NetworkConfig struct {
	Ports   [][][]string // sender i contacts receiver j worker k at ports[i][j]
	IPAddrs []string
}

type NetworkBigInt struct {
	*big.Int
}

func init() {
	gob.Register(NetworkBigInt{})
}

func NewTestNetwork(n int, numWorkers int) []*Network {
	readers := make([]io.Reader, n*n*numWorkers)
	writers := make([]io.Writer, n*n*numWorkers)
	for i := 0; i < n*n*numWorkers; i++ {
		readers[i], writers[i] = io.Pipe()
	}

	out := make([]*Network, n)
	for i := 0; i < n; i++ {
		out[i] = &Network{
			myIdx:     i,
			senders:   make([][]io.Writer, n),
			sendLocks: make([][]sync.Mutex, n),
			receivers: make([][]io.Reader, n),
			recvLocks: make([][]sync.Mutex, n),
			bytesSent: make([][]int64, n),
		}

		for j := 0; j < n; j++ {
			out[i].senders[j] = make([]io.Writer, numWorkers)
			out[i].receivers[j] = make([]io.Reader, numWorkers)
			out[i].bytesSent[j] = make([]int64, numWorkers)
			out[i].sendLocks[j] = make([]sync.Mutex, numWorkers)
			out[i].recvLocks[j] = make([]sync.Mutex, numWorkers)
			for k := 0; k < numWorkers; k++ {
				out[i].senders[j][k] = writers[(i*n+j)*numWorkers+k]
				out[i].receivers[j][k] = readers[(j*n+i)*numWorkers+k]
				out[i].bytesSent[j][k] = 0
			}
		}
	}
	return out
}

// Input: port numbers to listen on and ip_addr:port pairs to
// establish connections with
func NewTCPNetwork(idx int, config *NetworkConfig) *Network {
	n := &Network{
		myIdx:     idx,
		senders:   make([][]io.Writer, len(config.IPAddrs)),
		receivers: make([][]io.Reader, len(config.IPAddrs)),
		bytesSent: make([][]int64, len(config.IPAddrs)),
		sendLocks: make([][]sync.Mutex, len(config.IPAddrs)),
		recvLocks: make([][]sync.Mutex, len(config.IPAddrs)),
	}

	// Set up receivers
	cert, err := tls.LoadX509KeyPair("net/test_cert/test_cert.crt", "net/test_cert/test_key.pem")
	if err != nil {
		panic(fmt.Sprintf("Failed to load certificate: %v", err))
	}
	done := make(chan bool)
	tlsConfig := &tls.Config{
		Certificates: []tls.Certificate{cert},
	}
	for i := 0; i < len(config.IPAddrs); i++ {
		if i == idx {
			continue
		}
		n.senders[i] = make([]io.Writer, len(config.Ports[i][idx]))
		n.receivers[i] = make([]io.Reader, len(config.Ports[i][idx]))
		n.bytesSent[i] = make([]int64, len(config.Ports[i][idx]))
		n.sendLocks[i] = make([]sync.Mutex, len(config.Ports[i][idx]))
		n.recvLocks[i] = make([]sync.Mutex, len(config.Ports[i][idx]))
		for j := 0; j < len(config.Ports[i][idx]); j++ {
			go func(connIdx int, workerIdx int) {
				listener, err := tls.Listen("tcp", config.Ports[connIdx][idx][workerIdx], tlsConfig)
				if err != nil {
					panic(fmt.Sprintf("Error listening on port: %s", err.Error()))
				}
				//log.Printf("Listening on %s\n", config.Ports[connIdx][idx][workerIdx])
				for {
					time.Sleep(5 * time.Second)
					conn, err := listener.Accept()
					if err != nil {
						fmt.Printf("Error accepting connection on port %s: %v\n", config.Ports[connIdx][idx][workerIdx], err)
						continue
					}
					if err = (conn.(*tls.Conn)).Handshake(); err != nil {
						fmt.Printf("Error handshaking connection on port %s: %v\n", config.Ports[connIdx][idx][workerIdx], err)
						continue
					}
					//log.Printf("Accepted connection on port %s\n", config.Ports[connIdx][idx][workerIdx])
					//conn.(*net.TCPConn).SetNoDelay(true)
					//conn.(*net.TCPConn).SetReadBuffer(4 * 65536) // make configurable based on block size
					n.receivers[connIdx][workerIdx] = conn
					done <- true
					break
				}
			}(i, j)
		}
	}

	// Kind of hacky, should probably do something better to make sure all listeners
	// set up before establishing connections
	time.Sleep(5 * time.Second)

	// Set up senders
	for i := 0; i < len(config.IPAddrs); i++ {
		if i == idx {
			continue
		}
		for j := 0; j < len(config.Ports[idx][i]); j++ {
			go func(connIdx int, workerIdx int) {
				for {
					conn, err := tls.Dial("tcp", fmt.Sprintf("%s%s", config.IPAddrs[connIdx], config.Ports[idx][connIdx][workerIdx]), &tls.Config{InsecureSkipVerify: true, ServerName: ""})
					if err != nil {
						fmt.Printf("Error dialing %s%s: %v\n", config.IPAddrs[connIdx], config.Ports[idx][connIdx][workerIdx], err)
						continue
					}
					//log.Printf("Made connection at %s%s\n", config.IPAddrs[i], config.Ports[idx][connIdx][workerIdx])
					//conn.(*net.TCPConn).SetNoDelay(true)
					//conn.(*net.TCPConn).SetWriteBuffer(4 * 65536) // make configurable based on block size
					n.senders[connIdx][workerIdx] = conn
					done <- true
					break
				}
				n.bytesSent[connIdx][workerIdx] = 0
			}(i, j)
		}
	}

	// Make sure all senders + receivers set up
	for i := 0; i < 2*(len(config.IPAddrs)-1)*len(config.Ports[0][0]); i++ {
		<-done
	}
	return n
}

func (n *Network) MyIdx() int {
	return n.myIdx
}

func (n *Network) SendParallel(idx int, workerIdx int, msg interface{}) {
	n.sendLocks[idx][workerIdx].Lock()
	defer n.sendLocks[idx][workerIdx].Unlock()
	var buf bytes.Buffer
	enc := gob.NewEncoder(&buf)
	err := enc.Encode(msg)
	if err != nil {
		panic(fmt.Sprintf("Failed to encode message: %v", err))
	}
	msgBytes := buf.Bytes()
	msgLen := uint32(len(msgBytes))
	var intBuf [4]byte
	binary.LittleEndian.PutUint32(intBuf[:], msgLen)
	sentBytes := 0
	for sentBytes < 4 {
		written, err := n.senders[idx][workerIdx].Write(intBuf[sentBytes:])
		if err != nil {
			panic(fmt.Sprintf("Failed to write message length: %v", err))
		}
		sentBytes += written
	}
	if err != nil {
		panic(fmt.Sprintf("Failed to write message length: %v", err))
	}

	sentBytes = 0
	for sentBytes < int(msgLen) {
		written, err := n.senders[idx][workerIdx].Write(msgBytes[sentBytes:])
		if err != nil {
			panic(fmt.Sprintf("Failed to write message: %v", err))
		}
		sentBytes += written
	}
	if int(sentBytes) != int(msgLen) {
		panic(fmt.Sprintf("Failed to send full message: sentBytes = %d, msgLen = %d", sentBytes, msgLen))
	}
	n.bytesSent[idx][workerIdx] += int64(msgLen) + 4 // Add 4 for int for size*/
}

func (n *Network) RecvParallel(idx int, workerIdx int, msg interface{}) {
	n.recvLocks[idx][workerIdx].Lock()
	defer n.recvLocks[idx][workerIdx].Unlock()
	var intBuf [4]byte
	_, err := io.ReadFull(n.receivers[idx][workerIdx], intBuf[:])
	if err != nil {
		panic(fmt.Sprintf("Failed to read message: %v", err))
	}
	msgLen := uint32(binary.LittleEndian.Uint32(intBuf[:]))
	msgBytes := make([]byte, msgLen)
	_, err = io.ReadFull(n.receivers[idx][workerIdx], msgBytes)
	if err != nil {
		panic(fmt.Sprintf("Failed to read message: %v", err))
	}
	dec := gob.NewDecoder(bytes.NewReader(msgBytes))
	err = dec.Decode(msg)
	if err != nil {
		fmt.Printf("Failed -- index %d, worker %d, msg len = %d, msg = %v\n", idx, workerIdx, msgLen, msg)
		panic(fmt.Sprintf("Failed to decode message: %v", err))
	}
}

func (n *Network) SendIntParallel(idx int, workerIdx int, msg int64) {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], uint64(msg))
	_, err := n.senders[idx][workerIdx].Write(buf[:])
	if err != nil {
		panic(fmt.Sprintf("Failed to write message: %v", err))
	}
}

func (n *Network) RecvIntParallel(idx int, workerIdx int, msg *int64) {
	var buf [8]byte
	_, err := io.ReadFull(n.receivers[idx][workerIdx], buf[:])
	if err != nil {
		panic(fmt.Sprintf("Failed to read message: %v", err))
	}
	*msg = int64(binary.LittleEndian.Uint64(buf[:]))
}

func (n *Network) SendUint64Parallel(idx int, workerIdx int, msg uint64) {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], uint64(msg))
	_, err := n.senders[idx][workerIdx].Write(buf[:])
	if err != nil {
		panic(fmt.Sprintf("Failed to write message: %v", err))
	}
}

func (n *Network) RecvUint64Parallel(idx int, workerIdx int, msg *uint64) {
	var buf [8]byte
	_, err := io.ReadFull(n.receivers[idx][workerIdx], buf[:])
	if err != nil {
		panic(fmt.Sprintf("Failed to read message: %v", err))
	}
	*msg = binary.LittleEndian.Uint64(buf[:])
}

func (n *Network) SendUint64(idx int, msg uint64) {
	n.SendUint64Parallel(idx, 0, msg)
}

func (n *Network) RecvUint64(idx int, msg *uint64) {
	n.RecvUint64Parallel(idx, 0, msg)
}

func (n *Network) SendInt(idx int, msg int64) {
	n.SendIntParallel(idx, 0, msg)
}

func (n *Network) RecvInt(idx int, msg *int64) {
	n.RecvIntParallel(idx, 0, msg)
}

func (n *Network) Send(idx int, msg interface{}) {
	n.SendParallel(idx, 0, msg)
}

func (n *Network) Recv(idx int, msg interface{}) {
	n.RecvParallel(idx, 0, msg)
}

func (n *Network) SendBytesParallel(idx int, workerIdx int, msg []byte) {
	n.senders[idx][workerIdx].Write(msg)
	n.bytesSent[idx][workerIdx] += int64(len(msg))
}

func (n *Network) RecvBytesParallel(idx int, workerIdx int, msg []byte) {
	io.ReadFull(n.receivers[idx][workerIdx], msg)
}

func (n *Network) SendBytes(idx int, msg []byte) {
	n.SendBytesParallel(idx, 0, msg)
}

func (n *Network) RecvBytes(idx int, msg []byte) {
	n.RecvBytesParallel(idx, 0, msg)
}

func (n *Network) SendShares(idx int, msg []share.Share) {
	shareBytes := unsafe.Slice((*byte)(unsafe.Pointer(&msg[0])), len(msg)*8)
	n.SendBytes(idx, shareBytes)
}

func (n *Network) RecvShares(idx int, msg []share.Share) {
	shareBytes := unsafe.Slice((*byte)(unsafe.Pointer(&msg[0])), len(msg)*8)
	n.RecvBytes(idx, shareBytes)
}

func (n *Network) SendBigInt(idx int, msg *big.Int) {
	//n.Send(idx, NetworkBigInt{msg})
	n.Send(idx, msg)
}

func (n *Network) RecvBigInt(idx int, msg *big.Int) {
	//var netBigInt NetworkBigInt
	//n.Recv(idx, &netBigInt)
	//msg.Set(netBigInt.Int)
	n.Recv(idx, &msg)
}

func (n *Network) SendBigIntParallel(idx int, workerIdx int, msg *big.Int) {
	n.SendParallel(idx, workerIdx, msg)
}

func (n *Network) RecvBigIntParallel(idx int, workerIdx int, msg *big.Int) {
	n.RecvParallel(idx, workerIdx, msg)
}

func (n *Network) SendBigIntsAsBytesParallel(idx int, workerIdx int, msg []*big.Int, mod *big.Int) {
	entrybytes := mod.BitLen() / 8 * len(msg)
	buf := make([]byte, entrybytes)
	for i := 0; i < len(msg); i++ {
		msg[i].FillBytes(buf[i*mod.BitLen()/8 : (i+1)*mod.BitLen()/8])
	}
	n.SendBytesParallel(idx, workerIdx, buf)
}

func (n *Network) SendBigIntsAsBytes(idx int, msg []*big.Int, mod *big.Int) {
	n.SendBigIntsAsBytesParallel(idx, 0, msg, mod)
}

func (n *Network) AllBytesSent() int64 {
	total := int64(0)
	for i := 0; i < len(n.bytesSent); i++ {
		for j := 0; j < len(n.bytesSent[i]); j++ {
			total += n.bytesSent[i][j]
		}
	}
	return total
}
