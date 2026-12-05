# asmr-opt: sysv-u64-ctz
.text
.globl asmr_trailing_loop
.type asmr_trailing_loop, @function
asmr_trailing_loop:
    movl $64, %eax
    testq %rdi, %rdi
    jz 2f
    xorl %eax, %eax
1:
    testb $1, %dil
    jnz 2f
    shrq $1, %rdi
    incq %rax
    jmp 1b
2:
    ret
.size asmr_trailing_loop, .-asmr_trailing_loop
.section .note.GNU-stack,"",@progbits
