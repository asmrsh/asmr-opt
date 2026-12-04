# asmr-opt: sysv-u64-mul
.text
.globl asmr_repeat_add
.type asmr_repeat_add, @function
asmr_repeat_add:
    xorl %eax, %eax
    testq %rsi, %rsi
    jz 2f
1:
    addq %rdi, %rax
    decq %rsi
    jnz 1b
2:
    ret
.size asmr_repeat_add, .-asmr_repeat_add
.section .note.GNU-stack,"",@progbits
