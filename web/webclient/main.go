//go:build js && wasm

package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"log"
	"net/rpc"
	"strconv"
	"sync"
	"syscall/js"

	"lightweb/codec"
	"lightweb/oram"
	"lightweb/params"
	"lightweb/query"
)

var lock sync.Mutex
var queryClient *query.Client

func main() {
	setContent("Loading...")

	js.Global().Set("linkClick", js.FuncOf(clientQuery))
	js.Global().Set("setupClient", js.FuncOf(setupClient))
	button := js.Global().Get("document").Call("getElementById", "dir-button")
	button.Call("addEventListener", "click", js.FuncOf(displayDirectoryButton))

	// Run forever
	select {}
}

func setStatus(st string) {
	doc := js.Global().Get("document")
	body := doc.Call("getElementById", "status")
	body.Set("innerHTML", st)
}

func setContent(html string) {
	doc := js.Global().Get("document")
	body := doc.Call("getElementById", "browse-frame")
	body.Set("innerHTML", html)
}

func handleError(err error, reject js.Value) {
	errorConstructor := js.Global().Get("Error")
	errorObject := errorConstructor.New(err.Error())
	reject.Invoke(errorObject)
}

func sha256Hex(input string) string {
	hash := sha256.Sum256([]byte(input))
	return hex.EncodeToString(hash[:])
}

func PrivateFetch(query string, reject js.Value) string {
	// Make the HTTP request

	log.Printf("Private Fetch: %s", query)
	//query = sha256Hex(query)
	var c *codec.ClientCodec
	c = codec.NewClientCodec(params.ServerBaseAddr + ":" + strconv.Itoa(params.ServerPort))
	client := rpc.NewClientWithCodec(c)
	defer client.Close()

	req := queryClient.StartQuery(query)
	if req == nil {
		//setStatus(fmt.Sprintf("Bad link, could not generate request for %s...", query))
		return ""
	}
	var resp oram.ReadReply

	err := client.Call("LeaderServer.ORAMRead", req, &resp)

	log.Printf("Error: %v", err)
	if err != nil {
		setStatus(fmt.Sprintf("Failed to do online query: %s.", err.Error()))
		handleError(err, reject)
		return ""
	}

	result := queryClient.FinishQuery(&resp)
	return string(result)
}

func clientQuery(this js.Value, args []js.Value) interface{} {
	log.Printf("clientQuery")
	if queryClient == nil {
		return nil
	}

	query := args[0].String()

	/*if !isDataQ {
		displayDirectory()
		return nil
	}*/

	setStatus(fmt.Sprintf("Fetching page %s -> %s...", args[0].String(), query))
	//setStatus(fmt.Sprintf("Fetching page %s...", query))

	handler := js.FuncOf(func(this js.Value, args []js.Value) interface{} {
		resolve := args[0]
		reject := args[1]

		// Run this code asynchronously
		go func() {
			result := PrivateFetch(query, reject)
			setContent(result)
			//setContent(fmt.Sprintf("Result: %s<br><br><a href='/%v'>New link %v</a>", result, nextIdx, nextIdx))

			setStatus("Waiting for click.")

			// Resolve the Promise
			resolve.Invoke("Done!")
		}()

		// The handler of a Promise doesn't return any value
		return nil
	})

	// Create and return the Promise object
	promiseConstructor := js.Global().Get("Promise")
	return promiseConstructor.New(handler)
}

// Sourced from:
//  https://withblue.ink/2020/10/03/go-webassembly-http-requests-and-promises.html
//
// Copyright (C) 2020 Alessandro Segala (ItalyPaleAle)
// License: MIT

func setupClient(this js.Value, args []js.Value) interface{} {
	// Get the URL as argument
	// args[0] is a js.Value, so we need to get a string out of it
	//requestUrl := args[0].String()

	// Handler for the Promise
	// We need to return a Promise because HTTP requests are blocking in Go
	handler := js.FuncOf(func(this js.Value, args []js.Value) interface{} {
		resolve := args[0]
		//reject := args[1]

		// Run this code asynchronously
		go func() {
			// Make the HTTP request

			// Read state from server
			var c *codec.ClientCodec
			c = codec.NewClientCodec(params.ServerBaseAddr + ":" + strconv.Itoa(params.ServerPort))
			client := rpc.NewClientWithCodec(c)
			defer client.Close()

			var resp oram.UrlsReply
			err := client.Call("LeaderServer.GetURLs", 0, &resp)
			if err != nil {
				setStatus(fmt.Sprintf("Failed to get directory: %s.", err.Error()))
				return
			}
			queryClient = query.NewClient(resp.URLs)

			setStatus("Waiting for click.")

			displayDirectory()

			// Resolve the Promise
			resolve.Invoke("Done!")
		}()

		// The handler of a Promise doesn't return any value
		return nil
	})

	// Create and return the Promise object
	promiseConstructor := js.Global().Get("Promise")
	return promiseConstructor.New(handler)
}

func displayDirectoryButton(this js.Value, args []js.Value) interface{} {
	displayDirectory()
	return nil
}

func displayDirectory() {
	setStatus("Fetching directory page")
	displayText := queryClient.GetDirectory()
	setStatus("Displaying directory, waiting for click.")
	setContent(displayText)
}
