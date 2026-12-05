# asmr-opt: sysv-u64-popcnt
.text
.globl asmr_population_loop
.type asmr_population_loop, @function
asmr_population_loop:
    xorl %eax, %eax
    testq %rdi, %rdi
    jz 2f
1:
    shrq $1, %rdi
    adcq $0, %rax
    testq %rdi, %rdi
    jnz 1b
2:
    ret
.size asmr_population_loop, .-asmr_population_loop
.section .note.GNU-stack,"",@progbits
