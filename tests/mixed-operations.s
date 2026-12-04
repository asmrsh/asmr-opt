.text
.globl _start
.type _start,@function
_start:
    movabsq $0x1122334455667788, %rax
    movl $0, %ebx
    movl $1, %r8d
    movq $-1, %r9
    movq $-4, %r10
    stc
    notq %rax # first complement
    bswapq %rax # reverse bytes
    notq %rax # retain the reversed result
    bswapq %rbx
    notq %rbx
    bswapq %rbx
    notq %r8
    leaq 7(%r8), %r8
    notq %r8
    leaq -2147483648(%r9), %r9
    notq %r9
    leaq -2147483648(%r9), %r9
    leaq 7(%r10), %r10
    notq %r10
    leaq -1(%r10), %r10
    jnc .Lbad
    movabsq $0x8877665544332211, %r11
    cmpq %r11, %rax
    jne .Lbad
    cmpq $-1, %rbx
    jne .Lbad
    cmpq $-6, %r8
    jne .Lbad
    testq %r9, %r9
    jne .Lbad
    cmpq $-5, %r10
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
