#!/bin/sh
set -eu

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

build/asmr-opt discover tests --fragments > "$tmp/Cpu.lean" 2> "$tmp/cpu.log"
build/asmr-opt discover tests --fragments --gpu > "$tmp/Gpu.lean" 2> "$tmp/gpu.log"
grep -q '^GPU filter: ' "$tmp/gpu.log"
grep -q '^CUDA screened [1-9]' "$tmp/gpu.log"
cmp "$tmp/Cpu.lean" "$tmp/Gpu.lean"
"${LAKE:-lake}" env lean -DwarningAsError=true "$tmp/Gpu.lean"
