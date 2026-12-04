.section .rodata
self_path:
    .asciz "/proc/self/exe"
core_name:
    .asciz "asmr-opt-core"
core_name_len = . - core_name
launch_error:
    .ascii "asmr-opt: cannot start asmr-opt-core next to the launcher\n"
launch_error_len = . - launch_error

.bss
.balign 16
core_path:
    .skip 4096 + core_name_len

.text
.globl _start
_start:
    # The initial stack holds argc, argv, a null, then envp.
    movq (%rsp), %r12
    leaq 8(%rsp), %r13
    leaq 8(%r13,%r12,8), %r14

    movl $89, %eax
    leaq self_path(%rip), %rdi
    leaq core_path(%rip), %rsi
    movl $4096, %edx
    syscall
    testq %rax, %rax
    jle .Lerror
    cmpq $4096, %rax
    jae .Lerror

    leaq core_path(%rip), %rdx
    leaq -1(%rdx,%rax), %rax
.Lbasename:
    cmpb $47, (%rax)
    je .Lcopy
    decq %rax
    cmpq %rdx, %rax
    jae .Lbasename
    jmp .Lerror

.Lcopy:
    leaq 1(%rax), %rdi
    leaq core_name(%rip), %rsi
    movl $core_name_len, %ecx
    cld
    rep movsb

    movl $59, %eax
    leaq core_path(%rip), %rdi
    movq %r13, %rsi
    movq %r14, %rdx
    syscall

.Lerror:
    movl $1, %eax
    movl $2, %edi
    leaq launch_error(%rip), %rsi
    movl $launch_error_len, %edx
    syscall
    movl $60, %eax
    movl $127, %edi
    syscall

.section .note.GNU-stack,"",@progbits
