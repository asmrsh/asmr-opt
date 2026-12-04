"""Compare the two certified ASFF statement-splitter rewrites on a pinned CPU."""

import argparse
from pathlib import Path
import statistics
import subprocess
import tempfile

ORIGINAL = """    movq  %rsi, %r8
    movq  %rdi, %rsi
    movq  %r8, %rdi
"""
REWRITES = {
    "original": ORIGINAL,
    "move-first": "    movq %rsi, %r8\n    xchgq %rsi, %rdi\n",
    "exchange-first": "    xchgq %rsi, %rdi\n    movq %rdi, %r8\n",
}
HARNESS = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern void asff_saf_split_stmt(const char *, unsigned char *);

static uint64_t ns(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC_RAW, &now);
    return (uint64_t)now.tv_sec * 1000000000 + now.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const char *short_lines[] = {"ret", "nop", "syscall", "pushq %rbp"};
    const char *mixed_lines[] = {
        "movq %rsi, %r8", "leaq 8(%rdi,%rax,2), %rcx",
        "cmpq $4096, %rax", "xchgq %rsi, %rdi",
    };
    const char **lines = strcmp(argv[1], "short") == 0 ? short_lines : mixed_lines;
    unsigned char output[448];
    uint64_t digest = 0;
    for (unsigned i = 0; i < 4; ++i) {
        memset(output, 0, sizeof(output));
        asff_saf_split_stmt(lines[i], output);
        for (unsigned j = 0; j < sizeof(output); ++j)
            digest = (digest ^ output[j]) * 1099511628211ULL;
    }

    unsigned long iterations = strtoul(argv[2], NULL, 10);
    for (unsigned i = 0; i < 10000; ++i) asff_saf_split_stmt(lines[i % 4], output);
    uint64_t start = ns();
    for (unsigned long i = 0; i < iterations; ++i)
        asff_saf_split_stmt(lines[i % 4], output);
    printf("%.4f %016llx\n", (double)(ns() - start) / iterations,
           (unsigned long long)digest);
    return 0;
}
"""


def build(asff, work):
    safety = (asff / "src/safety.s").read_text()
    anchor = "asff_saf_split_stmt:\n" + ORIGINAL
    if safety.count(anchor) != 1:
        raise RuntimeError("the expected ASFF source window has changed")
    start = safety.index(anchor)
    end = safety.index("\n# Find the pending edges", start)
    includes = "\n".join(line for line in safety[:start].splitlines() if line.startswith(".include "))
    prologue = includes + "\n.text\n.p2align 6\n.globl asff_saf_split_stmt\n"
    body = safety[start:end]
    harness = work / "harness.c"
    harness.write_text(HARNESS)
    for name, replacement in REWRITES.items():
        asm = work / f"{name}.s"
        obj = work / f"{name}.o"
        asm.write_text(prologue + body.replace(anchor, "asff_saf_split_stmt:\n" + replacement))
        subprocess.run(["as", "--64", "--fatal-warnings", "-I", "include",
                        "-I", ".asmr/include", "-o", obj, asm], cwd=asff, check=True)
        subprocess.run(["cc", "-O3", "-no-pie", "-Wl,-z,noexecstack", "-o", work / name,
                        harness, obj], check=True)


def benchmark(work, cpu, profile, rounds, iterations):
    names = list(REWRITES)
    measurements = {name: [] for name in names}
    ratios = {name: [] for name in names[1:]}
    digest = None
    for round_index in range(rounds + 1):
        order = names[round_index % len(names):] + names[:round_index % len(names)]
        if round_index % 2:
            order.reverse()
        timings = {}
        for name in order:
            output = subprocess.check_output(
                ["taskset", "-c", str(cpu), work / name, profile, str(iterations)], text=True)
            ns, observed = output.split()
            if digest is None:
                digest = observed
            if observed != digest:
                raise RuntimeError(f"parse results differ for {name}")
            timings[name] = float(ns)
        if round_index == 0:
            continue
        for name in names:
            measurements[name].append(timings[name])
        for name in ratios:
            ratios[name].append(100 * (timings[name] / timings["original"] - 1))

    print(f"CPU {cpu}, {profile}, {rounds} rounds, {iterations} calls per sample", flush=True)
    for name in names:
        median = statistics.median(measurements[name])
        paired = f", paired median {statistics.median(ratios[name]):+.2f}%" if name in ratios else ""
        print(f"  {name:<15} {median:>7.2f} ns/call{paired}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asff", type=Path)
    parser.add_argument("--cpu", type=int, action="append", required=True)
    parser.add_argument("--rounds", type=int, default=15)
    parser.add_argument("--iterations", type=int, default=5_000_000)
    args = parser.parse_args()
    if args.rounds < 3 or args.iterations < 1:
        parser.error("require at least 3 rounds and positive iterations")
    with tempfile.TemporaryDirectory(prefix="asmr-opt-bench-") as directory:
        work = Path(directory)
        build(args.asff.resolve(), work)
        for cpu in args.cpu:
            for profile in ("short", "mixed"):
                benchmark(work, cpu, profile, args.rounds, args.iterations)


if __name__ == "__main__":
    main()
