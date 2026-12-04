LAKE ?= lake
ASMR ?= asmr
BENCHMARK ?= benchmark
NVCC ?= nvcc
CUDA_ARCH ?= sm_89

.PHONY: all gpu check check-gpu benchmark stack-rss clean
all:
	$(LAKE) build
	$(ASMR) build
	install -m 755 .lake/build/bin/asmr-opt-core build/asmr-opt-core

gpu: all build/asmr-opt-gpu

build/asmr-opt-gpu: gpu/filter.cu
	mkdir -p build
	$(NVCC) -O3 -arch=$(CUDA_ARCH) $< -o $@

check: all
	$(LAKE) env lean -DwarningAsError=true tests/Axioms.lean
	LAKE="$(LAKE)" sh tests/integration.sh

check-gpu: gpu
	LAKE="$(LAKE)" sh tests/gpu.sh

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
