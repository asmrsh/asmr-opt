#!/bin/sh
set -eu

cli="$PWD/build/asmr-opt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

"$cli" rules > "$tmp/rules"
test "$(wc -l < "$tmp/rules")" -eq 6
"$cli" scan tests/fixture.s > "$tmp/findings"
while IFS= read -r theorem; do
    grep -q "${theorem#AsmrOpt.}" "$tmp/findings"
done < "$tmp/rules"

"$cli" rewrite tests/fixture.s > "$tmp/rewritten.s"
"$cli" rewrite "$tmp/rewritten.s" > "$tmp/second.s"
cmp "$tmp/rewritten.s" "$tmp/second.s"
test "$(grep -c 'movl %edi, %edi' "$tmp/rewritten.s")" -eq 1
grep -q '^    # duplicate zero extension$' "$tmp/rewritten.s"
grep -q '^    # asff: allow — intentional self-move test$' "$tmp/rewritten.s"

as --64 -o "$tmp/original.o" tests/fixture.s
as --64 -o "$tmp/rewritten.o" "$tmp/rewritten.s"
for kind in original rewritten; do
    objcopy -O binary -j .text "$tmp/$kind.o" "$tmp/$kind.text"
    ld -o "$tmp/$kind" "$tmp/$kind.o"
    "$tmp/$kind"
done
original_bytes=$(wc -c < "$tmp/original.text")
rewritten_bytes=$(wc -c < "$tmp/rewritten.text")
test "$((original_bytes - rewritten_bytes))" -eq 23
printf 'Fixture .text: %s -> %s bytes; both binaries passed\n' "$original_bytes" "$rewritten_bytes"

cat > "$tmp/barriers.s" <<'ASM'
.text
    movl %eax, %ebx
    movl %ebx, %eax
    movq %rsp, %rsp
    movq %rdi, %rax
    movl %eax, %eax
    notq %rax
.Lentry:
    notq %rax
    bswapq %rax
    bswapq %rbx
    movq (%rdi), %rax
    movq (%rdi), %rax
    ret
ASM
"$cli" rewrite "$tmp/barriers.s" > "$tmp/barriers.out"
cmp "$tmp/barriers.s" "$tmp/barriers.out"

printf '.text\r\n\tnotq %%r8\r\n\t# between instructions\r\n\tnotq %%r8 # preserved\r\n\tret\r\n' > "$tmp/crlf.s"
printf '.text\r\n\t# between instructions\r\n\t# preserved\r\n\tret\r\n' > "$tmp/crlf.expected"
"$cli" rewrite "$tmp/crlf.s" > "$tmp/crlf.out"
cmp "$tmp/crlf.expected" "$tmp/crlf.out"

for input in '.intel_syntax noprefix' '.code32' '.include "missing.inc"' '#NO_APP' \
             'movq %rax, %rax; ret' '/* block comment */' 'bogus %rax'; do
    printf '.text\n%s\n    movq %%rax, %%rax\n' "$input" > "$tmp/unsupported.s"
    if "$cli" rewrite "$tmp/unsupported.s" > "$tmp/rejected" 2> "$tmp/error"; then
        printf 'Should reject %s\n' "$input" >&2
        exit 1
    fi
    test ! -s "$tmp/rejected"
done

mkdir "$tmp/workspace"
cp tests/fixture.s "$tmp/workspace/input.s"
cp "$tmp/unsupported.s" "$tmp/workspace/unsupported.s"
ln -s "$tmp/workspace" "$tmp/workspace/link"
"$cli" scan "$tmp/workspace" > "$tmp/scan" 2> "$tmp/summary"
grep -q '1 file(s) scanned, 1 skipped, 8 removable instruction(s)' "$tmp/summary"

ln -s "$cli" "$tmp/asmr-opt"
(cd "$tmp" && ./asmr-opt rules) | cmp "$tmp/rules" -
