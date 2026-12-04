LAKE ?= lake
ASMR ?= asmr
BENCHMARK ?= benchmark

.PHONY: all check benchmark stack-rss clean
all:
	$(LAKE) build
	$(ASMR) build
	install -m 755 .lake/build/bin/asmr-opt-core build/asmr-opt-core

check: all
	$(LAKE) env lean -DwarningAsError=true tests/Axioms.lean
	LAKE="$(LAKE)" sh tests/integration.sh

benchmark: all
	build/asmr-opt rewrite tests/$(BENCHMARK).s > build/benchmark-rewritten.s
	as --64 -o build/benchmark-original.o tests/$(BENCHMARK).s
	as --64 -o build/benchmark-rewritten.o build/benchmark-rewritten.s
	ld -o build/benchmark-original build/benchmark-original.o
	ld -o build/benchmark-rewritten build/benchmark-rewritten.o
	hyperfine --warmup 3 --runs 15 --shell=none build/benchmark-original build/benchmark-rewritten

stack-rss: all
	python3 tests/stack-rss.py

clean:
	$(LAKE) clean
	$(ASMR) clean
