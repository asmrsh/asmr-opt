.text
.globl _start
_start:
    movl $80000000, %ecx
    xorl %eax, %eax
.Lloop:
    notq %rax
    notq %rax
    bswapq %rax
    bswapq %rax
    incq %rax
    decl %ecx
    jnz .Lloop
    cmpq $80000000, %rax
    setne %dil
    movzbl %dil, %edi
    movl $60, %eax
    syscall
.section .note.GNU-stack,"",@progbits
