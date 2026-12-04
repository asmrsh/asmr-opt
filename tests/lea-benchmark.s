.text
.globl _start
_start:
    movl $80000000, %ecx
    xorl %eax, %eax
.Lloop:
    leaq 1(%rax), %rax
    leaq 2(%rax), %rax
    leaq -1(%rax), %rax
    decl %ecx
    jnz .Lloop
    cmpq $160000000, %rax
    setne %dil
    movzbl %dil, %edi
    movl $60, %eax
    syscall
.section .note.GNU-stack,"",@progbits
