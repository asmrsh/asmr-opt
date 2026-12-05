.text
.globl _start
.type _start,@function
_start:
    movabsq $0x1122334400000005, %rax
    movabsq $0x5566778800000007, %rdi
    stc
    movl %eax, %edx
    movl %edx, %edx # adjacent zero extension
    jnc .Lbad
    cmpq $5, %rdx
    jne .Lbad

    stc
    movl %eax, %ecx
    movq %rdi, %rax
    movl %ecx, %ecx # zero extension after independent move
    jnc .Lbad
    cmpq $5, %rcx
    jne .Lbad
    cmpq %rdi, %rax
    jne .Lbad

    movl %eax, %ecx
    movq %rdi, %rcx
    movl %ecx, %ecx # high bits were restored by the intervening write
    cmpq $7, %rcx
    jne .Lbad

    movq %rdi, %r8
    movq %r8, %rdi
    movq %rcx, %r8 # overwrites the earlier copy
    cmpq $7, %r8
    jne .Lbad

    movl $11, %r10d
    movl $13, %r11d
    stc
    movq %r10, %r9
    movq %r11, %r10 # its comment survives
    movq %r9, %r11
    jnc .Lbad
    cmpq $13, %r10
    jne .Lbad
    cmpq $11, %r11
    jne .Lbad
    cmpq $11, %r9
    jne .Lbad
    xorl %edi, %edi
    jmp .Lexit
.Lbad:
    movl $1, %edi
.Lexit:
    movl $60, %eax
    syscall
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
