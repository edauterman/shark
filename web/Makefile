
GO_OPTS=GOOS=js GOARCH=wasm
all: build

.PHONY: build build/client.wasm static serve clean

clean:
	rm -rf build/*

build: build/client.wasm static

static: static/*
	mkdir -p build
	cp -R static/* build

build/client.wasm:
	cd webclient && $(GO_OPTS) go build -o ../build/client.wasm

serve: build
#	killall -q webserver; true
#	cd ../cmd/webserver && go build && ./webserver &
	cd build && python3 -m http.server

