# asmr-opt

<!-- readmeter:views -->
![README](https://github.com/LIghtJUNction/gh-readmeter/releases/download/portfolio-readmeters/repo-1483951248.gif)![README views (estimated)](https://img.shields.io/badge/dynamic/json?url=https%3A%2F%2Fapi.github.com%2Frepos%2FLIghtJUNction%2Fgh-readmeter%2Freleases%2Fassets%2F872106715&query=%24.download_count&label=README%20%E6%9F%A5%E7%9C%8B%E6%AC%A1%E6%95%B0%EF%BC%88%E4%BC%B0%E7%AE%97%EF%BC%89&style=flat-square&labelColor=24292f&color=087f70)
<!-- /readmeter:views -->

用 Lean 证明 x86-64 局部指令序列等价，再扫描和改写 GNU as AT&T 源码。ASMR 构建零 libc 的入口程序，入口执行同目录的 Lean 核心。匹配器和证明一起编译。

## 构建与运行

需要 Linux x86-64、ASMR、ASFF、GNU binutils、C 编译工具链，以及 Lean 4。用 Elan 时，仓库的 `lean-toolchain` 会选定 Lean 4.36.0。

```sh
make
build/asmr-opt rules
build/asmr-opt scan tests/fixture.s
build/asmr-opt scan path/to/project
build/asmr-opt discover tests/discover.s > build/DiscoveryProofs.lean
lake env lean build/DiscoveryProofs.lean
build/asmr-opt rewrite tests/fixture.s > optimized.s
make check
```

目录扫描递归处理小写扩展名 `.s`，跳过隐藏目录、`build/` 和符号链接，并报告无法处理的文件。单文件出错返回状态码 2。扫描会调用 GNU as 校验输入，改写还会校验输出，成功后才向标准输出写入源码。重定向时请使用单独的输出路径。

## 自动搜索与证明

`discover` 在直线代码中检查长度为 2 至 4 条的窗口，每个窗口使用至多 3 个通用寄存器。它枚举由这些寄存器和有限位移池构成的 0、1 或 2 条指令替换，按指令数选择严格更短的候选。位移池最多 4 个非零有符号 32 位值，来自窗口里的位移及其取负、求和和求差。支持寄存器 `movq`、`movl`、`notq`、`bswapq`、`xchgq` 和单基址 `leaq`。标签、控制流、栈操作和未建模指令均形成窗口边界。

搜索用每个寄存器入口值作为符号执行。Lean 已证明，两个成功执行的窗口如果给全部寄存器算出相同的符号表达式，它们在任意初始状态下都会产生相同的寄存器、RFLAGS 和内存状态。每处命中输出一个 Lean 定理，`by decide` 在 Lean 内核中比较两个窗口的符号结果。搜索范围和化简能力决定能找到哪些替换。

```sh
build/asmr-opt discover path/to/file.s > build/Proofs.lean
lake env lean -DwarningAsError=true build/Proofs.lean
```

对含外部 `.include` 的项目，可用 `build/asmr-opt discover path/to/project --fragments` 检查 `.s`、`.S` 和 `.inc` 中的显式 AT&T 指令。片段模式跳过宏体和明确标注的非 64 位 AT&T 区域。每份证明对应输出注释中的字面指令窗口。完整文件模式会用 GNU as 校验原文件，两种模式都会汇编校验生成的候选序列。命中报告写到标准错误，证明写到标准输出，源码保持原样。

`tests/discover.s` 里的两个窗口均由搜索求解。其中一处把保存临时寄存器的三次复制缩成一次复制和一次交换，另一处把「复制、取反、重新复制」缩成一次复制。集成测试重新检验证明，并检查混淆 32 位零扩展和 64 位复制的错误证明会被拒绝。

### GPU 批量筛选

CUDA 后端在 NVIDIA GPU 上用 8 组输入并行运行候选，每批最多处理 256 个窗口。它把样本结果一致的候选交给 Lean 符号执行器，只有全状态等价检查通过才会输出证明。GPU 和 CPU 模式共用候选池，证明文件可用同一个 Lean 命令复查。

```sh
make gpu NVCC=/opt/cuda/bin/nvcc
build/asmr-opt discover .. --fragments --gpu > build/GpuProofs.lean 2> build/gpu-scan.log
lake env lean -DwarningAsError=true build/GpuProofs.lean
```

`make gpu` 默认生成 Ada GPU（`sm_89`）可运行的后端。其他架构可通过 `CUDA_ARCH` 指定设备对应的目标。CUDA 设备名、窗口数和候选数写到标准错误。 `make check-gpu` 对比同一批测试源码的 CPU 和 GPU 证明输出，并重新运行 Lean 检查。

### GPU 有界穷举

```sh
build/asmr-opt discover .. --fragments --exhaustive > build/Exhaustive.lean 2> build/exhaustive.log
lake env lean -DwarningAsError=true build/Exhaustive.lean

rg --files -0 -g '*.s' -g '*.S' -g '*.inc' /path/to/source > build/sources.nul
build/asmr-opt discover build/sources.nul --files-from --fragments --exhaustive \
  > build/CorpusProofs.lean 2> build/corpus.log
lake env lean -DwarningAsError=true build/CorpusProofs.lean
```

`--exhaustive` 启用 CUDA，枚举所有起点的 1 至 8 条连续指令窗口，包括彼此重叠的窗口。每个窗口最多使用 4 个寄存器，替换限于同一指令集合、窗口已有寄存器和最多 4 个派生位移。搜索 0 至 3 条指令且严格短于原窗口的替换。文件清单使用 NUL 分隔，支持路径中的空格。日志记录窗口数、寄存器超限数、枚举数、GPU 留下的候选数、Lean 证实数和未判定数。

每个通过的候选都输出 `rewrite_N` 和 `reverse_N`。保留两个方向便于在目标 CPU 和实际输入上测量后选择。Lean 证明模型中的状态等价，指令数、机器码大小和运行时间须分别比较。相同指令数的替换、超过上限的窗口及指令模型之外的操作超出当前搜索范围。

## 规则

源和目标均用 AT&T 的源操作数在前顺序。定理和可执行匹配器位于 [Rules.lean](AsmrOpt/Rules.lean) 和 [Stack.lean](AsmrOpt/Stack.lean)。规则表列出每条替换的推导依据和相关参考资料。

| 规则 | 变换 | Lean 定理 | 推导依据与参考资料 |
| --- | --- | --- | --- |
| 64 位自复制 | 删除 `movq r, r` | `dropSelfMov64` | 寄存器自复制恒等，[PeepHole Optimizer 规则表](https://github.com/dheerajchandra28/PeepHole_optimizer/blob/a1dc41a8bb132b051867a81bf710701b8eaff68d/README.md#L21-L23) |
| 重复复制 | 保留两条相同 `movq` 或 `movl` 中的第一条 | `dropDuplicateMov` | 同宽复制的幂等性，[PeepHole Optimizer 规则表](https://github.com/dheerajchandra28/PeepHole_optimizer/blob/a1dc41a8bb132b051867a81bf710701b8eaff68d/README.md#L21-L23) |
| 覆盖前一次复制 | 连续写同一目的寄存器，且后一次的源独立于该目的寄存器时，保留后一次 | `dropOverwrittenMov` | 死复制消除，[LLVM MachineCopyPropagation](https://www.llvm.org/doxygen/MachineCopyPropagation_8cpp_source.html#l01018) |
| 64 位复制回源 | `movq a, b; movq b, a` 保留第一条 | `dropCopyBack64` | 反向复制保持源寄存器的值，[PeepHole Optimizer 规则表](https://github.com/dheerajchandra28/PeepHole_optimizer/blob/a1dc41a8bb132b051867a81bf710701b8eaff68d/README.md#L21-L23) |
| 删除重复清高位 | `movl a32, b32; movl b32, b32` 保留第一条 | `dropRepeatedZeroExtend32` | 第一次 32 位写入已清零目的寄存器的高 32 位 |
| 跨复制删除重复清高位 | `movl a32, b32; mov c, d; movl b32, b32` 保留前两条，要求中间复制的目的不是 `b` | `dropZeroExtend32AfterMove` | 中间的 32 位或 64 位复制保持 `b`；在 ripgrep 生成的汇编中命中 |
| 保留临时值并交换 | `movq a, t; movq b, a; movq t, b` → `movq a, t; xchgq a, b`，要求三个不同的通用寄存器且不涉及 `%rsp` | `swapCopiesWithTemp64` | 交换后保留 `t = a` 的入口值；在 ASFF、fd、ripgrep 和 zoxide 中命中 |
| 两次按位取反 | 删除同一寄存器上的两条 `notq` | `dropDoubleNot64` | 双重取反恒等式，[Lean 位向量引理](https://lean-lang.org/doc/api/Init/Data/BitVec/Lemmas.html#BitVec.not_not) |
| 两次字节反转 | 删除同一寄存器上的两条 `bswapq` | `dropDoubleBswap64` | 两次字节反转恢复原值，[LLVM IR 化简](https://llvm.org/doxygen/InstructionSimplify_8cpp_source.html#l06777) |
| 零位移自写回 | 删除 `leaq (r), r` | `dropZeroLea64` | 零位移地址恒等，[AMD 优化指南中的 32 位示例](https://kib.kiev.ua/x86docs/AMD/Optimization/22007J-Athlon_code_optimization_guide.pdf#page=81) |
| 合并地址计算 | `leaq a(base), dst; leaq b(dst), dst` 合为 `leaq sum(base), dst`，其中 `sum = a+b` 在有符号 32 位范围内 | `fuseLea64` | 基于位移加法结合律整理 |
| 合并复制和地址计算 | `movq src, dst; leaq a(dst), dst` 合为 `leaq a(src), dst` | `fuseMovLea64` | 基于寄存器复制传播整理 |
| 在目的寄存器取反 | `notq src; movq src, dst; notq src` 改为 `movq src, dst; notq dst`，且 `src ≠ dst` | `moveNotToDestination64` | 基于按位取反的对合性质整理 |
| 在目的寄存器反转字节 | `bswapq src; movq src, dst; bswapq src` 改为 `movq src, dst; bswapq dst`，且 `src ≠ dst` | `moveBswapToDestination64` | 基于字节反转的对合性质整理 |
| 消除字节反转前后的取反 | `notq r; bswapq r; notq r` → `bswapq r` | `dropNotAroundBswap64` | 字节反转与按位取反可交换，[LLVM 字节反转与位运算变换](https://reviews.llvm.org/D6407) · x86-64 窥孔规则整理 |
| 消除取反前后的字节反转 | `bswapq r; notq r; bswapq r` → `notq r` | `dropBswapAroundNot64` | 字节反转与按位取反可交换，[LLVM 字节反转与位运算变换](https://reviews.llvm.org/D6407) · x86-64 窥孔规则整理 |
| 取反之间的 LEA | `notq r; leaq k(r), r; notq r` → `leaq delta(r), r`，其中 `delta = -k` 必须在 `int32` 范围内 | `negateLeaBetweenNot64` | 基于二补数恒等式推导 · x86-64（`notq` / `leaq`）窥孔规则整理 |
| 消除取反前后的等位移 LEA | `leaq k(r), r; notq r; leaq k(r), r` → `notq r`，无需编码新位移 | `dropEqualLeaAroundNot64` | 基于二补数恒等式推导 · x86-64（`notq` / `leaq`）窥孔规则整理 |
| 合并取反前后的不同位移 | `leaq a(r), r; notq r; leaq b(r), r` → `notq r; leaq delta(r), r`，其中 `a ≠ b` 且 `delta = b-a` 必须在 `int32` 范围内 | `fuseLeaAroundNot64` | 基于二补数恒等式推导 · x86-64（`notq` / `leaq`）窥孔规则整理 |
| 省略未使用的栈空间 | 删除同一段直线代码两端互相抵消的 `leaq -n(%rsp), %rsp` 和 `leaq n(%rsp), %rsp`，中间指令都必须与栈指针无关 | `dropEmptyStackFrame64` | 无栈依赖时，成对的栈指针调整抵消，[GCC 栈调整分析](https://github.com/gcc-mirror/gcc/blob/releases/gcc-3.0/gcc/regmove.c#L2244-L2261)，[Zilles 的栈指针优化](https://zilles.cs.illinois.edu/papers/zilles-phdthesis.pdf#page=50) |
| 去除私有临时槽读写 | `pushq src; popq dst` → `movq src, dst`，要求 `pushq` 行有 `# asmr-opt: private-stack` 注释 | `dropPrivateStackPushPop64` | 私有临时槽的写入值可直接传给目的寄存器，[Tanenbaum 等的搬运示例](https://research.vu.nl/en/publications/the-design-of-very-fast-portable-compilers/)，[UMass 的窥孔优化示例](https://people.cs.umass.edu/~verts/cmpsci201/spr_2004/Lecture_34_2004-05-03_Compiler_Issues.pdf#page=2) |
| 自交换 | 删除 `xchgq r, r` | `dropSelfExchange64` | 寄存器与自身交换保持原值 |
| 两次交换 | 同一对寄存器交换两次，删除两条指令，操作数顺序可不同 | `dropDoubleExchange64` | 交换的对合性质 |
| 复制后交换 | `movq a, b; xchgq a, b` → `movq a, b` | `dropExchangeAfterCopy64` | 等值寄存器交换保持原值 |
| 交换后复制 | `xchgq a, b; movq a, b` → `movq b, a` | `fuseExchangeThenCopy64` | 两个寄存器最终均为 `b` 的初始值 |
| 合并三次交换 | `xchgq a, b; xchgq c, d; xchgq a, b` → `xchgq c', d'`，其中 `c'` 和 `d'` 是将 `c`、`d` 中的寄存器名按 `a ↔ b` 对调后的结果 | `fuseExchangeConjugation64` | 置换的共轭恒等式 |
| 交换之间的取反 | `xchgq a, b; notq r; xchgq a, b` → `notq r'`，其中 `r'` 是交换前与 `r` 对应的寄存器 | `fuseExchangeAroundNot64` | 置换共轭将一元操作移到原寄存器 |
| 交换之间的字节反转 | `xchgq a, b; bswapq r; xchgq a, b` → `bswapq r'`，其中 `r'` 是交换前与 `r` 对应的寄存器 | `fuseExchangeAroundBswap64` | 同一置换共轭恒等式 |

对于 `movq a, b; movq b, a; movq c, b`，改写会先应用 `dropCopyBack64`，再应用 `dropOverwrittenMov`。当 `c ≠ b` 时结果只剩 `movq c, b`。

`scan PATH --allow-xchg` 和 `rewrite FILE --allow-xchg` 启用从复制序列引入 `xchgq` 的规则。它缩短机器码，运行时间取决于微架构和依赖链。现有基准在 ASFF 混合输入上观察到这类替换可能变慢。

`notq` / `leaq` 规则在 64 位模 $2^{64}$ 算术下使用 $\sim(\sim x+k)=x-k$ 和 $\sim(x+a)+b=\sim x+(b-a)$。生成新的 `leaq` 时，先在整数上计算 `-k` 或 `b-a`，结果必须在 `[-2147483648, 2147483647]` 内。位移超出范围时保留原序列。比如 `k = INT32_MIN` 时，`-k` 无法编码；两条等位移的 `leaq` 仍能直接抵消，因为替换只保留 `notq`。

[指令模型](AsmrOpt/Model.lean)用 64 位位向量表示寄存器，`movl` 的写入会清零目的寄存器的高 32 位。普通规则对任意初始通用寄存器、RFLAGS 和数据内存状态证明等价。私有临时槽规则证明寄存器、RFLAGS 以及临时槽之外的每一个内存字节相等。匹配器返回的每个替换都携带证明，两条和三条指令的匹配还证明了指令数减少。字节反转的位向量恒等式由 Lean 的 `bv_decide` 检查。指令语义依据 [Intel 指令集手册](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)。

文本扫描匹配显式通用寄存器。`xchgq` 规则限定为两个 64 位寄存器，带内存操作数的交换具有隐式锁语义，并形成改写边界。[Intel XCHG 指令语义](https://intel.github.io/SDM/instruction/XCHG.html)。参与改写的栈指针操作限于 `leaq disp(%rsp), %rsp` 调整，`pushq` 和 `popq` 的操作数必须是其他通用寄存器。LEA 规则匹配单基址和规范的有符号十进制位移，省略位移视为零。标签、指令和受支持的汇编指示语都会形成边界，空行和普通注释可穿过。文件使用默认 GNU as 64 位 AT&T 语法，支持独立标签、`.text`、`.globl`/`.global`、函数的 `.type`/`.size` 及 GNU-stack 声明。包含宏、include、编码指令、语法或位宽切换的文件会被跳过。

证明覆盖局部指令序列结束时的机器状态。源码解析、GNU as 和对应的 x86-64 指令语义属于验证边界。改写会移动代码地址，适用于通过标签引用代码的程序。固定布局、读取或修改自身代码、依赖指令间单步事件和执行时间的程序超出这个模型。

## 整函数算法替换

```sh
build/asmr-opt algorithm scan tests/repeated-add.s
build/asmr-opt algorithm rewrite tests/repeated-add.s > build/multiply.s
build/asmr-opt algorithm rewrite tests/trailing-zeros.s > build/ctz.s
build/asmr-opt algorithm rewrite tests/population-count.s > build/popcnt.s
```

搜索窗口内的短序列借鉴了 GNU Superopt 的有界枚举。整函数规则从循环的返回值出发，尝试用标量指令直接计算，再用 Lean 证明等价。对照 [GNU Superopt](https://ftp.gnu.org/gnu/superopt/) 和 [Souper](https://github.com/google/souper)。

| 原算法 | 替换 | 动态指令数（含 `ret`） | Lean 正向定理 |
| --- | --- | --- | --- |
| 循环累加 `n` 次 | `movq`、`imulq` | `4 + 3n` → 3 | `repeatedAddToMultiply` |
| 右移直到最低位为 1 | `bsfq`、`movl`、`cmovzq` | 零输入 4 条，其他输入 `7 + 5·ctz(x)` 条 → 4 | `trailingLoopToBsf` |
| 右移并用 `adcq` 累加移出的位 | `popcntq` | `4 + 4·bit_length(x)` → 2 | `populationLoopToPopcnt` |
| 无符号除以 1000 | 先右移 3 位，再取乘积高 64 位并右移 4 位 | 5 → 7 | `divide1000ToMultiplyHigh` |
| 无符号除以 1,000,000 | 取乘积高 64 位并右移 18 位 | 5 → 6 | `divideMillionToMultiplyHigh` |

扫描器匹配独立单函数 GAS 文件中的固定指令序列和内部数字标签。实际改写要求独立注释声明调用约定。

- `# asmr-opt: sysv-u64-mul` 以 `%rdi`、`%rsi` 为输入，返回低 64 位乘积，允许覆盖 `%rsi`。
- `# asmr-opt: sysv-u64-ctz` 以 `%rdi` 为输入，零输入返回 64。Lean 对零输入时 `BSF` 目的寄存器的任意值证明 `CMOVZ` 都会得到 64。
- `# asmr-opt: sysv-u64-popcnt` 以 `%rdi` 为输入，同时声明部署目标支持 `POPCNT`，由调用方保证该 CPU 特性。
- `# asmr-opt: sysv-u64-quotient-1000` 和 `# asmr-opt: sysv-u64-quotient-1000000` 以 `%rdi` 为被除数，只返回商，允许覆盖 `%rcx` 和 `%rdx`。匹配形状为 `movq %rdi,%rax; xorq %rdx,%rdx; movq $除数,%rcx; divq %rcx; ret`。

这些规则都在 `%rax` 返回结果，允许改写算术标志。两条位计数规则还允许覆盖 `%rdi`。Lean 对全部 64 位输入证明循环终止、返回值双向等价，以及其余通用寄存器和数据内存等价。定值除法还证明原指令的商能放进 64 位寄存器。CLI 验证两版源码可汇编，证明覆盖 x86-64 指令和控制流的模型。扫描会报告两个方向的定理，`make check` 检查规则表中每条定理的公理依赖。证明见 [Algorithm.lean](AsmrOpt/Algorithm.lean)。

## Base64 批量编码

`algorithm scan` 也识别 `b64_encode6 input, out` 的完整标量宏。改写后用 `PDEP` 拆出 8 个六位索引，用 SSSE3 转成标准 Base64 字符，再一次写出 8 字节。每次宏展开从 40 条指令减到 16 条。Lean 证明对所有 64 位输入字和标准字母表，改写前后每个内存字节相同。见 [Base64.lean](AsmrOpt/Base64.lean)。

```sh
build/asmr-opt algorithm scan tests/base64-encode6.s
build/asmr-opt algorithm rewrite tests/base64-encode6.s > build/base64-encode6.s
```

改写要求 `.macro` 上一行有独立注释 `# asmr-opt: base64-rfc4648-bmi2-ssse3`。这声明目标 CPU 支持 BMI2 和 SSSE3，且每次宏展开均满足以下条件。

- 输入和输出分别有 8 字节普通内存可读和可写，允许一次非对齐的 8 字节写入。输出不与字母表或生成的只读常量重叠，调用方只观察宏结束时的写入结果。
- `out` 是独立于代码位置的固定字节位移。
- `3(%r10)` 开始的 64 字节是只读的 RFC 4648 标准字母表。
- `%r14`、`%r15`、`%rbp`、`%xmm0` 至 `%xmm2` 和算术标志在宏之后可以覆盖。

## 栈空间

GCC 的栈调整合并 pass 明确跳过先分配再释放的情况。Zilles 的方案分析叶函数，并重定位相对栈指针的访存。本项目的等式适用于已经生成的 x86-64 `LEA` 对，匹配窗口中的指令必须与栈指针无关。

```asm
    leaq -4096(%rsp), %rsp
    pushq %rdi # asmr-opt: private-stack
    popq %rax
    leaq 4096(%rsp), %rsp
```

这段代码可改写为 `movq %rdi, %rax`。注释声明 `pushq` 写入的 8 字节是普通、可写的私有临时槽，本次 `popq` 读回后，程序和其他执行上下文都不会观察该值。该规则保留槽外的内存，并移除一次栈写和一次栈读。低位寄存器的 `pushq; popq` 也可能比一条 64 位 `movq` 少一个编码字节，此规则优先减少栈访问。

空帧规则可覆盖多条寄存器指令。调用、标签、显式访问栈指针或者内存的未建模指令都会截断匹配。扫描报告每处替换去除的局部栈字节数。程序级峰值还取决于其他栈帧和实际访问的页。

`make stack-rss` 用只通过已标注临时槽访问栈的合成程序测试 Linux 的驻留内存。程序本来会触碰 512 个 4 KiB 栈页，移除读写后，`/proc/<pid>/smaps` 的 `[stack]` RSS 从 2060 KiB 降到 12 KiB。

## 验证

`make check` 检查证明的公理依赖、CLI 规则与定理名、32 位零扩展、标签边界以及原程序和改写程序的运行结果。基础测试删掉 8 条指令，`.text` 从 73 字节降到 50 字节。高阶测试删掉 5 条指令，`.text` 从 95 字节降到 79 字节，并检查了有符号 32 位位移的上下界以及改写前后的进位标志。 混合指令测试删掉 9 条指令，`.text` 从 148 字节降到 112 字节，并验证了位移取负或求差超出编码范围时的行为。 寄存器交换测试删掉 7 条指令，`.text` 从 94 字节降到 78 字节，并检查进位标志、反向操作数顺序和内存操作数边界。

`make benchmark` 使用 Hyperfine 对比同一个 8000 万次迭代的循环。它每次迭代移除两条 `notq` 和两条 `bswapq`。在 i9-12900HX 上，15 次测量均值从 106.9 ms 降至 20.4 ms。该结果针对这个循环，实际程序的收益取决于 CPU 和指令上下文。

`make benchmark BENCHMARK=lea-benchmark` 把循环内 3 条 `leaq` 合为 1 条，循环体缩短 8 字节。在同一台 i9-12900HX 上分别绑到性能核和能效核，各测量 25 次。性能核均值为 17.0 → 17.2 ms，没有观测到加速。能效核均值为 67.6 → 23.0 ms，约加速 2.9 倍。

`python3 tests/bench-asff.py ../asff --cpu 8 --cpu 17` 比较 ASFF `asff_saf_split_stmt` 原实现和两种通过 Lean 检查的 `movq` / `xchgq` 替换。测试从 ASFF 源码提取函数，用两组输入比较每次调用的耗时并校验解析结果。CPU 编号应按本机拓扑调整。在 i9-12900HX 的混合输入测量中，两个较短版本在性能核上多用约 1.7% 至 2.1% 的时间，在能效核上多用约 2.4%。同一次实验中，性能核处理短指令时，两个较短版本分别少用约 2.5% 和 2.1% 的时间。
