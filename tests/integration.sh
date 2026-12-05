#!/bin/sh
set -eu

cli="$PWD/build/asmr-opt"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

check_binaries() {
    label=$1
    as --64 -o "$tmp/original.o" "$2"
    as --64 -o "$tmp/rewritten.o" "$3"
    for kind in original rewritten; do
        objcopy -O binary -j .text "$tmp/$kind.o" "$tmp/$kind.text"
        ld -o "$tmp/$kind" "$tmp/$kind.o"
        "$tmp/$kind"
    done
    original_bytes=$(wc -c < "$tmp/original.text")
    rewritten_bytes=$(wc -c < "$tmp/rewritten.text")
    test "$((original_bytes - rewritten_bytes))" -eq "$4"
    printf '%s .text: %s -> %s bytes; both binaries passed\n' "$label" "$original_bytes" "$rewritten_bytes"
}

"$cli" rules > "$tmp/rules"
test "$(wc -l < "$tmp/rules")" -eq 28
"$cli" scan tests/fixture.s > "$tmp/findings"
"$cli" scan tests/advanced.s >> "$tmp/findings"
"$cli" scan tests/mixed-operations.s >> "$tmp/findings"
"$cli" scan tests/stack.s >> "$tmp/findings"
"$cli" scan tests/exchange.s >> "$tmp/findings"
"$cli" scan tests/corpus-copies.s --allow-xchg >> "$tmp/findings"
while IFS= read -r theorem; do
    grep -q "${theorem#AsmrOpt.}" "$tmp/findings"
done < "$tmp/rules"

"$cli" rewrite tests/fixture.s > "$tmp/rewritten.s"
"$cli" rewrite "$tmp/rewritten.s" > "$tmp/second.s"
cmp "$tmp/rewritten.s" "$tmp/second.s"
test "$(grep -c 'movl %edi, %edi' "$tmp/rewritten.s")" -eq 1
grep -q '^    # duplicate zero extension$' "$tmp/rewritten.s"
grep -q '^    # asff: allow — intentional self-move test$' "$tmp/rewritten.s"

check_binaries Fixture tests/fixture.s "$tmp/rewritten.s" 23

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

"$cli" rewrite tests/advanced.s > "$tmp/advanced.s"
"$cli" rewrite "$tmp/advanced.s" > "$tmp/advanced.second"
cmp "$tmp/advanced.s" "$tmp/advanced.second"
grep -qx '    # intermediate address' "$tmp/advanced.s"
grep -qx '    leaq -3(%r8), %r9 # final address' "$tmp/advanced.s"
grep -qx '    leaq 12(%r9), %r10' "$tmp/advanced.s"
grep -qx '    notq %r11 # complemented result' "$tmp/advanced.s"
grep -qx '    bswapq %r12' "$tmp/advanced.s"
check_binaries Advanced tests/advanced.s "$tmp/advanced.s" 16

cat > "$tmp/bounds.s" <<'ASM'
.text
    leaq 2147483647(%rdi), %rax
    leaq 1(%rax), %rax
    nop
    leaq -2147483648(%rdi), %rax
    leaq -1(%rax), %rax
    nop
    leaq 42(%rax), %rax
    leaq -42(%rax), %rax
    nop
    leaq 2147483646(%rdi), %rax
    leaq 1(%rax), %rax
    nop
    leaq -2147483647(%rdi), %rax
    leaq -1(%rax), %rax
    nop
    leaq 1(%rdi), %rax
    leaq 1(%rax), %rcx
    nop
    leaq 010(%rdi), %rax
    leaq 1(%rax), %rax
    nop
    leaq 4(%rdi,%rsi,2), %rax
    leaq 1(%rax), %rax
    nop
    notq %rdi
    movl %edi, %eax
    notq %rdi
    nop
    bswapq %rax
    movq %rax, %rdx
.Lboundary:
    bswapq %rax
    ret
ASM
"$cli" rewrite "$tmp/bounds.s" > "$tmp/bounds.out"
test "$(grep -c 'leaq 2147483647(%rdi), %rax' "$tmp/bounds.out")" -eq 2
test "$(grep -c 'leaq -2147483648(%rdi), %rax' "$tmp/bounds.out")" -eq 2
test "$(grep -c 'leaq -1(%rax), %rax' "$tmp/bounds.out")" -eq 1
test "$(grep -c 'leaq 1(%rax), %rax' "$tmp/bounds.out")" -eq 3
grep -q 'leaq 1(%rax), %rcx' "$tmp/bounds.out"
grep -q 'leaq 010(%rdi), %rax' "$tmp/bounds.out"
grep -q 'leaq 4(%rdi,%rsi,2), %rax' "$tmp/bounds.out"
test "$(grep -c 'notq %rdi' "$tmp/bounds.out")" -eq 2
test "$(grep -c 'bswapq %rax' "$tmp/bounds.out")" -eq 2
if grep -q '42(%rax)' "$tmp/bounds.out"; then
    exit 1
fi

"$cli" rewrite tests/mixed-operations.s > "$tmp/mixed.s"
"$cli" rewrite "$tmp/mixed.s" > "$tmp/mixed.second"
cmp "$tmp/mixed.s" "$tmp/mixed.second"
grep -qx '    # first complement' "$tmp/mixed.s"
grep -qx '    # reverse bytes' "$tmp/mixed.s"
grep -qx '    bswapq %rax # retain the reversed result' "$tmp/mixed.s"
grep -qx '    notq %rbx' "$tmp/mixed.s"
grep -qx '    leaq -7(%r8), %r8' "$tmp/mixed.s"
grep -qx '    notq %r9' "$tmp/mixed.s"
grep -qx '    leaq -8(%r10), %r10' "$tmp/mixed.s"
check_binaries Mixed-operation tests/mixed-operations.s "$tmp/mixed.s" 36

cat > "$tmp/mixed-bounds.s" <<'ASM'
.text
    notq %rax
    leaq -2147483648(%rax), %rax
    notq %rax
    nop
    leaq -2147483648(%rax), %rax
    notq %rax
    leaq 2147483647(%rax), %rax
    nop
    notq %rax
    leaq 7(%rax), %rbx
    notq %rax
    nop
    leaq 2147483647(%rax), %rax
    notq %rax
    leaq -1(%rax), %rax
    nop
    notq %rax
    bswapq %rax
.Lboundary:
    notq %rax
    ret
ASM
"$cli" rewrite "$tmp/mixed-bounds.s" > "$tmp/mixed-bounds.out"
test "$(grep -c 'leaq -2147483648(%rax), %rax' "$tmp/mixed-bounds.out")" -eq 3
test "$(grep -c 'leaq 2147483647(%rax), %rax' "$tmp/mixed-bounds.out")" -eq 1
test "$(grep -c 'notq %rax' "$tmp/mixed-bounds.out")" -eq 8
grep -q 'leaq 7(%rax), %rbx' "$tmp/mixed-bounds.out"

"$cli" scan tests/stack.s > "$tmp/stack.findings"
grep -q 'dropPrivateStackPushPop64 .* -8 B stack' "$tmp/stack.findings"
grep -q 'dropEmptyStackFrame64 .* -4096 B stack' "$tmp/stack.findings"
"$cli" rewrite tests/stack.s > "$tmp/stack.s"
grep -qx '    leaq 5(%rdi), %r9' "$tmp/stack.s"
"$cli" rewrite "$tmp/stack.s" > "$tmp/stack.second"
cmp "$tmp/stack.s" "$tmp/stack.second"
check_binaries Stack tests/stack.s "$tmp/stack.s" 19

cat > "$tmp/stack-barriers.s" <<'ASM'
.text
    leaq -32(%rsp), %rsp
    pushq %rax
    popq %rbx
    leaq 32(%rsp), %rsp
    nop
    leaq -32(%rsp), %rsp
    movq %rsp, %rbx
    leaq 32(%rsp), %rsp
    nop
    leaq -32(%rsp), %rsp
    movq (%rsp), %rbx
    leaq 32(%rsp), %rsp
    nop
    leaq -32(%rsp), %rsp
    call .Lcallee
    leaq 32(%rsp), %rsp
    nop
    leaq -32(%rsp), %rsp
.Lcallee:
    leaq 32(%rsp), %rsp
    nop
    leaq -32(%rsp), %rsp
    movq %rax, %rbx
    leaq 64(%rsp), %rsp
    ret
ASM
"$cli" rewrite "$tmp/stack-barriers.s" > "$tmp/stack-barriers.out"
cmp "$tmp/stack-barriers.s" "$tmp/stack-barriers.out"

cat > "$tmp/nested-stack.s" <<'ASM'
.text
    leaq -32(%rsp), %rsp
    movq %rax, %rbx
    leaq -64(%rsp), %rsp
    notq %rax
    leaq 64(%rsp), %rsp
    bswapq %rbx
    leaq 32(%rsp), %rsp
    ret
ASM
cat > "$tmp/nested-stack.expected" <<'ASM'
.text
    movq %rax, %rbx
    notq %rax
    bswapq %rbx
    ret
ASM
"$cli" rewrite "$tmp/nested-stack.s" > "$tmp/nested-stack.out"
cmp "$tmp/nested-stack.expected" "$tmp/nested-stack.out"

"$cli" rewrite tests/exchange.s > "$tmp/exchange.s"
"$cli" rewrite "$tmp/exchange.s" > "$tmp/exchange.second"
cmp "$tmp/exchange.s" "$tmp/exchange.second"
grep -qx '    movq %r8, %r9' "$tmp/exchange.s"
grep -qx '    movq %r9, %rax' "$tmp/exchange.s"
test "$(grep -c 'xchgq' "$tmp/exchange.s")" -eq 1
grep -qx '    xchgq %r8, %r10' "$tmp/exchange.s"
grep -qx '    notq %r8' "$tmp/exchange.s"
grep -qx '    bswapq %r8' "$tmp/exchange.s"
check_binaries Exchange tests/exchange.s "$tmp/exchange.s" 28

"$cli" rewrite tests/corpus-copies.s > "$tmp/corpus-default.s"
"$cli" rewrite tests/corpus-copies.s --allow-xchg > "$tmp/corpus-xchg.s"
grep -qx '    # adjacent zero extension' "$tmp/corpus-default.s"
grep -qx '    # zero extension after independent move' "$tmp/corpus-default.s"
grep -qx '    movl %ecx, %ecx # high bits were restored by the intervening write' "$tmp/corpus-default.s"
grep -qx '    movq %r11, %r10 # its comment survives' "$tmp/corpus-default.s"
grep -qx '    # its comment survives' "$tmp/corpus-xchg.s"
grep -qx '    xchgq %r10, %r11' "$tmp/corpus-xchg.s"
"$cli" rewrite "$tmp/corpus-xchg.s" --allow-xchg > "$tmp/corpus-xchg.second"
cmp "$tmp/corpus-xchg.s" "$tmp/corpus-xchg.second"
check_binaries Corpus-default tests/corpus-copies.s "$tmp/corpus-default.s" 12
check_binaries Corpus-xchg tests/corpus-copies.s "$tmp/corpus-xchg.s" 15

"$cli" algorithm scan tests > "$tmp/algorithms"
grep -q 'repeated-add.s:.*AsmrOpt.Algorithm.repeatedAddToMultiply' "$tmp/algorithms"
grep -q 'AsmrOpt.Algorithm.multiplyToRepeatedAdd' "$tmp/algorithms"
sed '/sysv-u64-mul/d' tests/repeated-add.s > "$tmp/unannotated.s"
"$cli" algorithm scan "$tmp/unannotated.s" > "$tmp/unannotated.scan"
grep -q 'rewrite requires # asmr-opt: sysv-u64-mul' "$tmp/unannotated.scan"
"$cli" algorithm rewrite tests/repeated-add.s > "$tmp/multiply.s"
grep -qx '    imulq %rsi, %rax' "$tmp/multiply.s"
as --64 -o "$tmp/repeated-add.o" tests/repeated-add.s
as --64 -o "$tmp/multiply.o" "$tmp/multiply.s"
objcopy --redefine-sym asmr_repeat_add=asmr_multiply "$tmp/multiply.o"
cat > "$tmp/algorithm.c" <<'EOF'
#include <stdint.h>

extern uint64_t asmr_repeat_add(uint64_t, uint64_t);
extern uint64_t asmr_multiply(uint64_t, uint64_t);

int main(void) {
    const uint64_t values[] = {0, 1, UINT64_MAX, UINT64_C(1) << 63, UINT64_C(0x87654321abcdef01)};
    const uint64_t counts[] = {0, 1, 2, 3, 129, 1024};
    for (unsigned i = 0; i < sizeof(values) / sizeof(*values); i++) {
        for (unsigned j = 0; j < sizeof(counts) / sizeof(*counts); j++) {
            uint64_t x = values[i], n = counts[j];
            if (asmr_repeat_add(x, n) != x * n || asmr_multiply(x, n) != x * n) return 1;
        }
        if (asmr_multiply(values[i], UINT64_MAX) != values[i] * UINT64_MAX) return 1;
    }
    return 0;
}
EOF
cc -o "$tmp/algorithm" "$tmp/algorithm.c" "$tmp/repeated-add.o" "$tmp/multiply.o"
"$tmp/algorithm"

for edit in '/sysv-u64-mul/d' 's/jnz 1b/jnz 2b/' 's/addq %rdi, %rax/addq %rsi, %rax/'; do
    sed "$edit" tests/repeated-add.s > "$tmp/algorithm-near-match.s"
    if "$cli" algorithm rewrite "$tmp/algorithm-near-match.s" > "$tmp/rejected" 2>/dev/null; then
        printf 'Accepted a near match for algorithm replacement\n' >&2
        exit 1
    fi
    test ! -s "$tmp/rejected"
done

grep -q 'trailing-zeros.s:.*AsmrOpt.Algorithm.trailingLoopToBsf' "$tmp/algorithms"
grep -q 'AsmrOpt.Algorithm.bsfToTrailingLoop' "$tmp/algorithms"
grep -q 'population-count.s:.*AsmrOpt.Algorithm.populationLoopToPopcnt' "$tmp/algorithms"
grep -q 'AsmrOpt.Algorithm.popcntToPopulationLoop' "$tmp/algorithms"
"$cli" algorithm rewrite tests/trailing-zeros.s > "$tmp/bsf.s"
"$cli" algorithm rewrite tests/population-count.s > "$tmp/popcnt.s"
grep -qx '    bsfq %rdi, %rax' "$tmp/bsf.s"
grep -qx '    cmovzq %rdi, %rax' "$tmp/bsf.s"
grep -qx '    popcntq %rdi, %rax' "$tmp/popcnt.s"
for source in tests/trailing-zeros.s tests/population-count.s; do
    for edit in '/asmr-opt:/d' 's/jz 2f/jnz 2f/' 's/shrq \$1/shrq $2/'; do
        sed "$edit" "$source" > "$tmp/bit-loop-near-match.s"
        if "$cli" algorithm rewrite "$tmp/bit-loop-near-match.s" > "$tmp/rejected" 2>/dev/null; then
            printf 'Accepted a near match for bit loop replacement\n' >&2
            exit 1
        fi
        test ! -s "$tmp/rejected"
    done
done
as --64 -o "$tmp/trailing-loop.o" tests/trailing-zeros.s
as --64 -o "$tmp/population-loop.o" tests/population-count.s
as --64 -o "$tmp/bsf.o" "$tmp/bsf.s"
as --64 -o "$tmp/popcnt.o" "$tmp/popcnt.s"
objcopy --redefine-sym asmr_trailing_loop=asmr_bsf "$tmp/bsf.o"
objcopy --redefine-sym asmr_population_loop=asmr_popcnt "$tmp/popcnt.o"
cat > "$tmp/bit-loops.c" <<'EOF'
#include <stdint.h>

extern uint64_t asmr_trailing_loop(uint64_t);
extern uint64_t asmr_bsf(uint64_t);
extern uint64_t asmr_population_loop(uint64_t);
extern uint64_t asmr_popcnt(uint64_t);

static int check(uint64_t x, int has_popcnt) {
    unsigned ctz = x ? __builtin_ctzll(x) : 64;
    unsigned count = __builtin_popcountll(x);
    return asmr_trailing_loop(x) == ctz && asmr_bsf(x) == ctz &&
        asmr_population_loop(x) == count && (!has_popcnt || asmr_popcnt(x) == count);
}

int main(void) {
    int has_popcnt = __builtin_cpu_supports("popcnt");
    if (!check(0, has_popcnt) || !check(UINT64_MAX, has_popcnt)) return 1;
    for (unsigned bit = 0; bit < 64; bit++) {
        uint64_t one = UINT64_C(1) << bit;
        if (!check(one, has_popcnt) || !check(~one, has_popcnt)) return 1;
    }
    uint64_t x = UINT64_C(0x87654321abcdef01);
    for (unsigned i = 0; i < 4096; i++) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if (!check(x, has_popcnt)) return 1;
    }
    return 0;
}
EOF
cc -o "$tmp/bit-loops" "$tmp/bit-loops.c" "$tmp/trailing-loop.o" "$tmp/population-loop.o" \
    "$tmp/bsf.o" "$tmp/popcnt.o"
"$tmp/bit-loops"

for divisor in 1000 1000000; do
    cat > "$tmp/divide-$divisor.s" <<EOF
# asmr-opt: sysv-u64-quotient-$divisor
.text
.globl divide_$divisor
.type divide_$divisor, @function
divide_$divisor:
    movq %rdi, %rax
    xorq %rdx, %rdx
    movq \$$divisor, %rcx
    divq %rcx
    ret
.size divide_$divisor, .-divide_$divisor
.section .note.GNU-stack,"",@progbits
EOF
    "$cli" algorithm scan "$tmp/divide-$divisor.s" > "$tmp/divide-$divisor.scan"
    "$cli" algorithm rewrite "$tmp/divide-$divisor.s" > "$tmp/reciprocal-$divisor.s"
    grep -qx '    mulq %rcx' "$tmp/reciprocal-$divisor.s"
    as --64 -o "$tmp/divide-$divisor.o" "$tmp/divide-$divisor.s"
    as --64 -o "$tmp/reciprocal-$divisor.o" "$tmp/reciprocal-$divisor.s"
    objcopy --redefine-sym "divide_$divisor=reciprocal_$divisor" "$tmp/reciprocal-$divisor.o"
    for edit in '/asmr-opt:/d' 's/xorq %rdx/xorq %rsi/' 's/divq %rcx/idivq %rcx/'; do
        sed "$edit" "$tmp/divide-$divisor.s" > "$tmp/division-near-match.s"
        if "$cli" algorithm rewrite "$tmp/division-near-match.s" > "$tmp/rejected" 2>/dev/null; then
            printf 'Accepted a near match for reciprocal division\n' >&2
            exit 1
        fi
        test ! -s "$tmp/rejected"
    done
done
grep -q 'AsmrOpt.Algorithm.divide1000ToMultiplyHigh' "$tmp/divide-1000.scan"
grep -q 'AsmrOpt.Algorithm.multiplyHighToDivide1000' "$tmp/divide-1000.scan"
grep -q 'AsmrOpt.Algorithm.divideMillionToMultiplyHigh' "$tmp/divide-1000000.scan"
grep -q 'AsmrOpt.Algorithm.multiplyHighToDivideMillion' "$tmp/divide-1000000.scan"
cat > "$tmp/division.c" <<'EOF'
#include <stdint.h>

typedef uint64_t (*Divide)(uint64_t);
extern uint64_t divide_1000(uint64_t), reciprocal_1000(uint64_t);
extern uint64_t divide_1000000(uint64_t), reciprocal_1000000(uint64_t);

static int check(uint64_t divisor, Divide original, Divide replacement) {
    uint64_t last = UINT64_MAX / divisor * divisor;
    uint64_t edges[] = {0, 1, divisor - 1, divisor, divisor + 1, last - 1, last, last + 1, UINT64_MAX};
    for (unsigned i = 0; i < sizeof(edges) / sizeof(edges[0]); i++) {
        uint64_t x = edges[i], expected = x / divisor;
        if (original(x) != expected || replacement(x) != expected) return 1;
    }
    uint64_t x = UINT64_C(0x87654321abcdef01);
    for (unsigned i = 0; i < 4096; i++) {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        if (original(x) != replacement(x)) return 1;
    }
    return 0;
}

int main(void) {
    return check(1000, divide_1000, reciprocal_1000) ||
           check(1000000, divide_1000000, reciprocal_1000000);
}
EOF
cc -o "$tmp/division" "$tmp/division.c" "$tmp/divide-1000.o" "$tmp/reciprocal-1000.o" \
    "$tmp/divide-1000000.o" "$tmp/reciprocal-1000000.o"
"$tmp/division"

grep -q 'base64-encode6.s:.*AsmrOpt.Base64.scalarToVectorEncode6' "$tmp/algorithms"
grep -q 'AsmrOpt.Base64.vectorToScalarEncode6' "$tmp/algorithms"
"$cli" algorithm rewrite tests/base64-encode6.s > "$tmp/base64-simd.s"
grep -qx '    pdepq %r15, %r14, %r14' "$tmp/base64-simd.s"
grep -qx '    pshufb %xmm1, %xmm2' "$tmp/base64-simd.s"
for edit in '/asmr-opt:/d' 's/shrq \$52/shrq $51/' 's/(\\out+7)/(\\out+6)/'; do
    sed "$edit" tests/base64-encode6.s > "$tmp/base64-near-match.s"
    if "$cli" algorithm rewrite "$tmp/base64-near-match.s" > "$tmp/rejected" 2>/dev/null; then
        printf 'Accepted a near match for Base64 macro replacement\n' >&2
        exit 1
    fi
    test ! -s "$tmp/rejected"
done
as --64 -o "$tmp/base64-scalar.o" tests/base64-encode6.s
as --64 -o "$tmp/base64-simd.o" "$tmp/base64-simd.s"
objcopy --redefine-sym asmr_base64_encode6=asmr_base64_simd "$tmp/base64-simd.o"
cat > "$tmp/base64.c" <<'EOF'
#include <stdint.h>
#include <string.h>

extern void asmr_base64_encode6(const uint8_t *, uint8_t *);
extern void asmr_base64_simd(const uint8_t *, uint8_t *);

int main(void) {
    const char alphabet[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    int has_vector = __builtin_cpu_supports("bmi2") && __builtin_cpu_supports("ssse3");
    uint64_t x = UINT64_C(0x87654321abcdef01);
    for (unsigned i = 0; i < 4096; i++) {
        uint8_t in[9], expected[10] = {0}, scalar[10] = {0}, simd[10] = {0};
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        for (unsigned j = 0; j < 8; j++) in[j + 1] = (uint8_t)(x >> (56 - j * 8));
        for (unsigned j = 0; j < 8; j++) expected[j + 1] = alphabet[(x >> (58 - j * 6)) & 63];
        asmr_base64_encode6(in + 1, scalar);
        if (memcmp(expected, scalar, sizeof(expected))) return 1;
        if (has_vector) {
            asmr_base64_simd(in + 1, simd);
            if (memcmp(expected, simd, sizeof(expected))) return 1;
        }
    }
    return 0;
}
EOF
cc -o "$tmp/base64" "$tmp/base64.c" "$tmp/base64-scalar.o" "$tmp/base64-simd.o"
"$tmp/base64"

cat > "$tmp/exchange-boundaries.s" <<'ASM'
.text
    xchgq %rax, (%rdi)
    xchgq %rax, (%rdi)
    nop
    movl %eax, %ebx
    xchgq %rax, %rbx
    nop
    xchgq %rax, %rbx
    movl %eax, %ebx
    nop
    xchgq %rsp, %rax
    xchgq %rsp, %rax
    nop
    xchgl %ebx, %ebx
    xchgq %rax, %rbx
.Lentry:
    xchgq %rbx, %rax
    ret
ASM
"$cli" rewrite "$tmp/exchange-boundaries.s" > "$tmp/exchange-boundaries.out"
cmp "$tmp/exchange-boundaries.s" "$tmp/exchange-boundaries.out"

"$cli" scan tests/discover.s > "$tmp/library"
test ! -s "$tmp/library"
"$cli" discover tests/discover.s > "$tmp/Certificate.lean" 2> "$tmp/discovery"
test "$(grep -c '^theorem rewrite_' "$tmp/Certificate.lean")" -eq 2
grep -q '3 → 2 instruction(s)' "$tmp/discovery"
grep -q '3 → 1 instruction(s)' "$tmp/discovery"
grep -q 'exchange' "$tmp/Certificate.lean"
"${LAKE:-lake}" env lean -DwarningAsError=true "$tmp/Certificate.lean"

cat >> "$tmp/Certificate.lean" <<'LEAN'
example (s : State) : run [.mov .w32 .rax .rbx] s = run [.mov .w64 .rax .rbx] s := by
  exact Symbolic.equivalent_of_signature _ _ (by decide) (by decide) s
LEAN
if "${LAKE:-lake}" env lean "$tmp/Certificate.lean" > "$tmp/invalid-proof" 2>&1; then
    printf 'Expected Lean to reject a replacement that loses 32-bit zero extension\n' >&2
    exit 1
fi
grep -iq 'decide.*proved' "$tmp/invalid-proof"

mkdir "$tmp/fragment-sources"
cat > "$tmp/fragment-sources/input.inc" <<'ASM'
.include "external.inc"
.macro example
    movq %rax, %rdx
    movq %rbx, %rax
    movq %rdx, %rbx
.endm
.code32
    movq %rax, %rdx
    movq %rbx, %rax
    movq %rdx, %rbx
.code64
    movq %rax, %rdx
    movq %rbx, %rax
    movq %rdx, %rbx
ASM
"$cli" discover "$tmp/fragment-sources" --fragments > "$tmp/Fragments.lean"
test "$(grep -c '^theorem rewrite_' "$tmp/Fragments.lean")" -eq 1
grep -q 'input.inc":12-14' "$tmp/Fragments.lean"
"${LAKE:-lake}" env lean -DwarningAsError=true "$tmp/Fragments.lean"

cat > "$tmp/algebra.s" <<'ASM'
.text
    notq %rax
    leaq 7(%rax), %rax
    notq %rax
    ret
ASM
"$cli" discover "$tmp/algebra.s" > "$tmp/Algebra.lean"
grep -q 'leaq -7(%rax), %rax' "$tmp/Algebra.lean"
"${LAKE:-lake}" env lean -DwarningAsError=true "$tmp/Algebra.lean"
