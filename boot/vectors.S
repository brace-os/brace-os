.section .vectors, "ax", %progbits
.balign 2048

.macro vec_slot idx
.balign 128
.L_vec_start_\idx:
    sub sp, sp, 304
    stp x0, x1, [sp, 0]
    mov x1, \idx
    b .L_trap_common
.if (. - .L_vec_start_\idx) > 128
    .error "vector slot exceeds 128 bytes"
.endif
.endm

vec_slot 0
vec_slot 1
vec_slot 2
vec_slot 3
vec_slot 4
vec_slot 5
vec_slot 6
vec_slot 7
vec_slot 8
vec_slot 9
vec_slot 10
vec_slot 11
vec_slot 12
vec_slot 13
vec_slot 14
vec_slot 15

.balign 128
.L_trap_common:
    stp x2, x3, [sp, 16]
    stp x4, x5, [sp, 32]
    stp x6, x7, [sp, 48]
    stp x8, x9, [sp, 64]
    stp x10, x11, [sp, 80]
    stp x12, x13, [sp, 96]
    stp x14, x15, [sp, 112]
    stp x16, x17, [sp, 128]
    stp x18, x19, [sp, 144]
    stp x20, x21, [sp, 160]
    stp x22, x23, [sp, 176]
    stp x24, x25, [sp, 192]
    stp x26, x27, [sp, 208]
    stp x28, x29, [sp, 224]

    mrs x2, sp_el0
    stp x30, x2, [sp, 240]
    mrs x2, elr_el1
    mrs x3, spsr_el1
    stp x2, x3, [sp, 256]
    mrs x2, esr_el1
    mrs x3, far_el1
    stp x2, x3, [sp, 272]
    mrs x2, tpidr_el0
    stp x2, xzr, [sp, 288]

    mov x0, sp
    bl el1_trap_dispatch

    ldr x2, [sp, 288]
    msr tpidr_el0, x2
    ldp x2, x3, [sp, 256]
    msr elr_el1, x2
    msr spsr_el1, x3
    ldp x30, x2, [sp, 240]
    msr sp_el0, x2

    ldp x28, x29, [sp, 224]
    ldp x26, x27, [sp, 208]
    ldp x24, x25, [sp, 192]
    ldp x22, x23, [sp, 176]
    ldp x20, x21, [sp, 160]
    ldp x18, x19, [sp, 144]
    ldp x16, x17, [sp, 128]
    ldp x14, x15, [sp, 112]
    ldp x12, x13, [sp, 96]
    ldp x10, x11, [sp, 80]
    ldp x8, x9, [sp, 64]
    ldp x6, x7, [sp, 48]
    ldp x4, x5, [sp, 32]
    ldp x2, x3, [sp, 16]
    ldp x0, x1, [sp, 0]
    add sp, sp, 304
    eret
