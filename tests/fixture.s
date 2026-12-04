.text
.globl _start
.type _start,@function
_start:
    movq $-1, %rdi
    movq %rdi, %rdi # asff: allow — intentional self-move test
    movl %edi, %edi
    movl %edi, %edi # duplicate zero extension
    stc
    movq %rdi, %rax
    movq %rax, %rdi # copy back
    nop
    movq %rdx, %r8
    movq %rax, %r8 # overwrite
    notq %r8 # complement
    notq %r8
    bswapq %r8
    bswapq %r8 # reverse again
    jnc .Lbad
    movabsq $4294967295, %r10
    cmpq %r10, %r8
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
