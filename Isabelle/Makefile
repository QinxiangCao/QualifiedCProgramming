ISABELLE ?= isabelle

.PHONY: all build clean

all: build

build:
	$(ISABELLE) build -o quick_and_dirty=false -D .

clean:
	$(ISABELLE) build -c -D .
