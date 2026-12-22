# SPDX-License-Identifier: Apache-2.0
# Enter a Rattle stack with a separate, OS-owned stack for calls into Win32.
# This function never returns: both initial entry and workers terminate in
# rt_dispatch. Keep one 32-byte Win64 home area on each native stack.
.text
.global rt_enter
rt_enter:
    sub $40, %rsp
    mov %rcx, %r12
    mov %rdx, %r13
    mov rt_tls(%rip), %ecx
    mov %rsp, %rdx
    call *__imp_TlsSetValue(%rip)
    test %eax, %eax
    jz 1f
    test %r13, %r13
    jnz 2f
    mov %r12, %rsp
    jmp rt_entry
1:
    mov $70, %ecx
    call *__imp_ExitProcess(%rip)
2:
    # New Rattle thread: resume the caller's post-spawn continuation with
    # the four arguments consumed by runtime::thread::run_child, not a copy
    # of the parent's native stack or its return chain.
    mov 16(%r13), %rsi
    mov 24(%r13), %rdx
    mov 40(%r13), %r8
    mov 48(%r13), %r9
    lea -32(%rsi), %rsp
    xor %eax, %eax
    jmp *56(%r13)

.global rt_gate
rt_gate:
    push %r9
    push %r8
    push %r10
    push %rdx
    push %rsi
    push %rdi
    push %rax
    push %r12
    lea 8(%rsp), %r12
    and $-16, %rsp
    sub $32, %rsp
    mov rt_tls(%rip), %ecx
    call *__imp_TlsGetValue(%rip)
    mov %rax, %rsp
    mov %r12, %rcx
    call rt_dispatch
    lea -8(%r12), %rsp
    pop %r12
    add $8, %rsp
    pop %rdi
    pop %rsi
    pop %rdx
    pop %r10
    pop %r8
    pop %r9
    ret
