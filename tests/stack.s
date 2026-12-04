.text
.globl _start
.type _start,@function
_start:
    movq %rsp, %r8
    movl $42, %edi
    stc
    leaq -4096(%rsp), %rsp
    pushq %rdi # asmr-opt: private-stack
    popq %r9
    leaq 5(%r9), %r9
    leaq 4096(%rsp), %rsp
    jnc .Lbad
    cmpq %r8, %rsp
    jne .Lbad
    cmpq $47, %r9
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
