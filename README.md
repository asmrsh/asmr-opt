# asmr-opt

用 Lean 证明 x86-64 局部指令序列等价，再扫描和改写 GNU as AT&T 源码。ASMR 构建零 libc 的入口程序，入口执行同目录的 Lean 核心。匹配器和证明一起编译。

## 构建与运行

需要 Linux x86-64、ASMR、ASFF、GNU binutils、C 编译工具链，以及 Lean 4。用 Elan 时，仓库的 `lean-toolchain` 会选定 Lean 4.36.0。

```sh
make
build/asmr-opt rules
build/asmr-opt scan tests/fixture.s
build/asmr-opt scan path/to/project
build/asmr-opt rewrite tests/fixture.s > optimized.s
make check
```

目录扫描递归处理小写扩展名 `.s`，跳过隐藏目录、`build/` 和符号链接，并报告无法处理的文件。单文件出错返回状态码 2。扫描会调用 GNU as 校验输入，改写还会校验输出，成功后才向标准输出写入源码。重定向时请使用单独的输出路径。

## 规则

源和目标均用 AT&T 的源操作数在前顺序。以下定理和可执行匹配器位于 [AsmrOpt/Rules.lean](AsmrOpt/Rules.lean)。

| 规则 | 变换 | Lean 定理 |
| --- | --- | --- |
| 64 位自复制 | 删除 `movq r, r` | `dropSelfMov64` |
| 重复复制 | 保留两条相同 `movq` 或 `movl` 中的第一条 | `dropDuplicateMov` |
| 覆盖前一次复制 | 连续写同一目的寄存器，且后一次的源独立于该目的寄存器时，保留后一次 | `dropOverwrittenMov` |
| 64 位复制回源 | `movq a, b; movq b, a` 保留第一条 | `dropCopyBack64` |
| 两次按位取反 | 删除同一寄存器上的两条 `notq` | `dropDoubleNot64` |
| 两次字节反转 | 删除同一寄存器上的两条 `bswapq` | `dropDoubleBswap64` |

[指令模型](AsmrOpt/Model.lean)用 64 位位向量表示寄存器，`movl` 的写入会清零目的寄存器的高 32 位。每个定理对任意初始通用寄存器、RFLAGS 和数据内存状态证明等价。匹配器返回的每个替换都携带证明，双指令匹配还证明了指令数减少。字节反转的位向量恒等式由 Lean 的 `bv_decide` 检查。指令语义依据 [Intel 指令集手册](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)。

文本扫描只匹配显式的寄存器操作数，并排除栈指针。标签、指令和受支持的汇编指示语都会形成边界，空行和普通注释可穿过。文件使用默认 GNU as 64 位 AT&T 语法，支持独立标签、`.text`、`.globl`/`.global`、函数的 `.type`/`.size` 及 GNU-stack 声明。包含宏、include、编码指令、语法或位宽切换的文件会被跳过。

证明覆盖局部指令序列结束时的机器状态。源码解析、GNU as 和对应的 x86-64 指令语义属于验证边界。改写会移动代码地址，适用于通过标签引用代码的程序。固定布局、读取或修改自身代码、依赖指令间单步事件和执行时间的程序超出这个模型。

## 验证

`make check` 检查证明的公理依赖、CLI 规则与定理名、32 位零扩展、标签边界以及原程序和改写程序的运行结果。测试程序删掉 8 条指令，`.text` 从 73 字节降到 50 字节。

`make benchmark` 使用 Hyperfine 对比同一个 8000 万次迭代的循环。它每次迭代移除两条 `notq` 和两条 `bswapq`。在 i9-12900HX 上，15 次测量均值从 106.9 ms 降至 20.4 ms。该结果针对这个循环，实际程序的收益取决于 CPU 和指令上下文。
