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

cat > "$tmp/four registers.S" <<'EOF'
/* mov %rax, %rax */
.text
    mov %rax, %r8
    mov %rbx, %rax
    mov %r8, %rbx
    mov %r8, %rcx
    ret
EOF
printf '%s\0' "$tmp/four registers.S" "$tmp/four registers.S" > "$tmp/files"
build/asmr-opt discover "$tmp/files" --fragments --exhaustive --files-from \
    > "$tmp/Exhaustive.lean" 2> "$tmp/exhaustive.log"
grep -q '4 → 3 instruction(s)' "$tmp/exhaustive.log"
grep -q '^1 file(s) scanned, 0 skipped' "$tmp/exhaustive.log"
grep -q ', 0 unresolved$' "$tmp/exhaustive.log"
test "$(grep -c '^theorem rewrite_' "$tmp/Exhaustive.lean")" \
    -eq "$(grep -c '^theorem reverse_' "$tmp/Exhaustive.lean")"
"${LAKE:-lake}" env lean -DwarningAsError=true "$tmp/Exhaustive.lean"
