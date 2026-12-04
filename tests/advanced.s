.text
.globl _start
.type _start,@function
_start:
    movq $-2, %r8
    stc
    leaq (%r8), %r8 # zero displacement
    leaq 5(%r8), %r9 # intermediate address
    leaq -8(%r9), %r9 # final address
    movq %r9, %r10
    leaq 12(%r10), %r10
    notq %r10 # restored source
    movq %r10, %r11
    notq %r10 # complemented result
    bswapq %r10
    movq %r10, %r12
    bswapq %r10
    jnc .Lbad
    cmpq $-5, %r9
    jne .Lbad
    cmpq $7, %r10
    jne .Lbad
    cmpq $-8, %r11
    jne .Lbad
    movabsq $0x0700000000000000, %r13
    cmpq %r13, %r12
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
