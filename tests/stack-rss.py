"""Compare resident pages of the main thread's stack on Linux."""

import os
from pathlib import Path
import select
import subprocess
import tempfile

PAGE_COUNT = 512


def source():
    page_size = os.sysconf("SC_PAGE_SIZE")
    lines = [".text", ".globl _start", "_start:", "movl $1, %edi"]
    for i in range(1, PAGE_COUNT + 1):
        offset = i * page_size
        lines += [
            f"leaq -{offset}(%rsp), %rsp",
            "pushq %rdi # asmr-opt: private-stack",
            "popq %rax",
            f"leaq {offset}(%rsp), %rsp",
        ]
    lines += [
        "movl $1, %eax",
        "leaq _start(%rip), %rsi",
        "movl $1, %edx",
        "syscall",
        "movl $34, %eax",
        "syscall",
        "movl $60, %eax",
        "xorl %edi, %edi",
        "syscall",
    ]
    return "\n".join(lines) + "\n"


def stack_rss(binary):
    with subprocess.Popen([binary], stdout=subprocess.PIPE) as process:
        try:
            if not select.select([process.stdout], [], [], 5)[0] or not process.stdout.read(1):
                raise RuntimeError(f"{binary.name} did not reach the measurement point")
            lines = Path(f"/proc/{process.pid}/smaps").read_text().splitlines()
            stack = next(i for i, line in enumerate(lines) if line.endswith("[stack]"))
            return next(int(line.split()[1]) for line in lines[stack:] if line.startswith("Rss:"))
        finally:
            if process.poll() is None:
                process.kill()


def main():
    root = Path(__file__).resolve().parent.parent
    with tempfile.TemporaryDirectory(prefix="asmr-opt-stack-") as temp:
        directory = Path(temp)
        original = directory / "original.s"
        optimized = directory / "optimized.s"
        original.write_text(source())
        with optimized.open("w") as output:
            subprocess.run([root / "build/asmr-opt", "rewrite", original], stdout=output, check=True)
        rss = []
        for asm in (original, optimized):
            obj = asm.with_suffix(".o")
            binary = asm.with_suffix("")
            subprocess.run(["as", "--64", "-o", obj, asm], check=True)
            subprocess.run(["ld", "-o", binary, obj], check=True)
            rss.append(stack_rss(binary))
        print(f"Linux [stack] RSS, {PAGE_COUNT} scratch pages: {rss[0]} -> {rss[1]} KiB")
        expected = PAGE_COUNT * os.sysconf("SC_PAGE_SIZE") // 1024
        if rss[0] - rss[1] < expected * 9 // 10:
            raise RuntimeError("expected most scratch pages to disappear from resident memory")


if __name__ == "__main__":
    main()
