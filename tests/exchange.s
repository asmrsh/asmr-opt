.text
.globl _start
.type _start,@function
_start:
    movl $3, %eax
    movl $7, %r8d
    movl $11, %r9d
    movl $13, %r10d
    stc
    xchgq %rax, %rax
    xchgq %rax, %r8
    xchgq %r8, %rax
    nop
    movq %r8, %r9
    xchgq %r9, %r8
    nop
    xchgq %rax, %r9
    movq %rax, %r9
    nop
    xchgq %r8, %r9
    xchgq %r9, %r10
    xchgq %r9, %r8
    xchgq %r8, %r9
    notq %r9
    xchgq %r9, %r8
    xchgq %r8, %r9
    bswapq %r9
    xchgq %r8, %r9
    jnc .Lbad
    cmpq $7, %rax
    jne .Lbad
    movabsq $0xf2ffffffffffffff, %r11
    cmpq %r11, %r8
    jne .Lbad
    cmpq $7, %r9
    jne .Lbad
    cmpq $7, %r10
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
