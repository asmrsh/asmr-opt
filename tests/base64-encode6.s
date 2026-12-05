# asmr-opt: base64-rfc4648-bmi2-ssse3
.macro b64_encode6 input, out
    movq \input, %r14
    bswapq %r14
    movq %r14, %r15
    shrq $58, %r15
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+0)(%r11,%r9)
    movq %r14, %r15
    shrq $52, %r15
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+1)(%r11,%r9)
    movq %r14, %r15
    shrq $46, %r15
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+2)(%r11,%r9)
    movq %r14, %r15
    shrq $40, %r15
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+3)(%r11,%r9)
    movq %r14, %r15
    shrq $34, %r15
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+4)(%r11,%r9)
    movq %r14, %r15
    shrq $28, %r15
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+5)(%r11,%r9)
    movl %r14d, %r15d
    shrl $22, %r15d
    andl $63, %r15d
    movzbl 3(%r15,%r10), %ebp
    movb %bpl, (\out+6)(%r11,%r9)
    shrl $16, %r14d
    andl $63, %r14d
    movzbl 3(%r14,%r10), %ebp
    movb %bpl, (\out+7)(%r11,%r9)
.endm

.text
.globl asmr_base64_encode6
.type asmr_base64_encode6, @function
asmr_base64_encode6:
    pushq %rbp
    pushq %r14
    pushq %r15
    leaq .Lalphabet(%rip), %r10
    movq %rsi, %r11
    xorl %r9d, %r9d
    b64_encode6 "(%rdi)", 1
    popq %r15
    popq %r14
    popq %rbp
    ret
.size asmr_base64_encode6, .-asmr_base64_encode6

.section .rodata
.Lalphabet:
    .byte 0, 0, 0
    .ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
.section .note.GNU-stack,"",@progbits
