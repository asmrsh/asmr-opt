.text
.globl _start
.type _start,@function
_start:
    movl $7, %eax
    movl $13, %ebx
    movq %rax, %rdx
    movq %rbx, %rax
    movq %rdx, %rbx
    nop
    movq %rax, %r8
    notq %r8
    movq %rax, %r8
    nop
    cmpq $13, %rax
    jne .Lbad
    cmpq $7, %rbx
    jne .Lbad
    cmpq $7, %rdx
    jne .Lbad
    cmpq $13, %r8
    jne .Lbad
    xorl %edi, %edi
    jmp .Lexit
.Lbad:
    movl $1, %edi
.Lexit:
    movl $60, %eax
    syscall
.size _start, .-_start
.section .note.GNU-stack,"",@progbits
