.section .data
.balign 8
boot_data_magic:
    .quad 0x42524143454f5331

.section .bss
.balign 8
svc_trap_ok:
    .skip 8
psci_method:
    .skip 8
el0_trap_ok:
    .skip 8
el1_resume_sp:
    .skip 8
el1_resume_pc:
    .skip 8
smp_online_count:
    .skip 8
saved_boot_el:
    .skip 8
.balign 16
fp_bank_dom1:
    .skip 544
.balign 16
fp_bank_dom2:
    .skip 544
.balign 8
fp_trap_count:
    .skip 8
fp_active_dom:
    .skip 8
fp_selftest_ok:
    .skip 8

.section .rodata
msg_hh_ok:
    .asciz "[BRACE-BOOT] HIGH_HALF_OK\n"
msg_vbar_ok:
    .asciz "[BRACE-BOOT] VBAR_OK\n"
msg_el3_ok:
    .asciz "[BRACE-BOOT] EL3_DROP_OK\n"
msg_el2_ok:
    .asciz "[BRACE-BOOT] EL2_DROP_OK\n"
msg_el1_ok:
    .asciz "[BRACE-BOOT] EL1_ENTRY_OK\n"
msg_data_ok:
    .asciz "[BRACE-BOOT] DATA_OK\n"
msg_dtb_ok:
    .asciz "[BRACE-BOOT] DTB_OK\n"
msg_dtb_none:
    .asciz "[BRACE-BOOT] DTB_NONE\n"
msg_gic_ok:
    .asciz "[BRACE-BOOT] GICV3_OK\n"
msg_smmu_ok:
    .asciz "[BRACE-BOOT] SMMUV3_OK\n"
msg_svc_ok:
    .asciz "[BRACE-BOOT] TRAP_SVC_OK\n"
msg_el0_ok:
    .asciz "[BRACE-BOOT] EL0_RMODE_OK\n"
msg_fp_ok:
    .asciz "[BRACE-BOOT] EL0_LAZY_FP_NEON_OK\n"
msg_smp_4_ok:
    .asciz "[BRACE-BOOT] SMP_4CPU_OK\n"
msg_smp_1_ok:
    .asciz "[BRACE-BOOT] SMP_1CPU_OK\n"
msg_smp_skip_el3:
    .asciz "[BRACE-BOOT] SMP_SKIP_EL3\n"
msg_all_ok:
    .asciz "[BRACE-BOOT] ALL_CHECKS_PASSED\n"
msg_fail:
    .asciz "[BRACE-BOOT] CHECK_FAILED\n"
str_psci:
    .asciz "psci"
str_method:
    .asciz "method"
str_smc:
    .asciz "smc"
str_hvc:
    .asciz "hvc"

.section .text.el0, "ax", %progbits
.balign 4096
.global el0_stub_start
el0_stub_start:
    mov x0, sp
    sub x0, x0, 16
    movz x1, 0xBEEF
    movk x1, 0xCAFE, lsl 16
    str x1, [x0]
    ldr x2, [x0]
    cmp x1, x2
    b.ne .L_el0_bad
    mov x0, 0x42
    svc 0x99
.L_el0_bad:
    mov x0, 0xFF
    svc 0x98
    b .L_el0_bad

el0_fp_dom1_stub:
    movi v0.16b, 0x11
    movi v1.16b, 0x22
    add v2.4s, v0.4s, v1.4s
    movi v31.16b, 0x5A
    umov x1, v2.d[0]
    umov x2, v2.d[1]
    movz x3, 0x3333
    movk x3, 0x3333, lsl 16
    movk x3, 0x3333, lsl 32
    movk x3, 0x3333, lsl 48
    cmp x1, x3
    b.ne .L_el0_bad
    cmp x2, x3
    b.ne .L_el0_bad
    umov x1, v31.d[0]
    umov x2, v31.d[1]
    movz x3, 0x5A5A
    movk x3, 0x5A5A, lsl 16
    movk x3, 0x5A5A, lsl 32
    movk x3, 0x5A5A, lsl 48
    cmp x1, x3
    b.ne .L_el0_bad
    cmp x2, x3
    b.ne .L_el0_bad
    movz x3, 0x00C0, lsl 16
    msr fpcr, x3
    movz x4, 0x0011
    movk x4, 0x0800, lsl 16
    msr fpsr, x4
    isb
    mrs x5, fpcr
    cmp x5, x3
    b.ne .L_el0_bad
    mrs x6, fpsr
    cmp x6, x4
    b.ne .L_el0_bad
    svc 0x9a
    b .L_el0_bad

el0_fp_dom2_stub:
    umov x1, v0.d[0]
    umov x2, v0.d[1]
    orr x1, x1, x2
    cbnz x1, .L_el0_bad
    umov x1, v1.d[0]
    umov x2, v1.d[1]
    orr x1, x1, x2
    cbnz x1, .L_el0_bad
    umov x1, v2.d[0]
    umov x2, v2.d[1]
    orr x1, x1, x2
    cbnz x1, .L_el0_bad
    umov x1, v31.d[0]
    umov x2, v31.d[1]
    orr x1, x1, x2
    cbnz x1, .L_el0_bad
    mrs x1, fpsr
    cbnz x1, .L_el0_bad
    mrs x1, fpcr
    cbnz x1, .L_el0_bad
    .irp reg, v3.16b,v4.16b,v5.16b,v6.16b,v7.16b,v8.16b,v9.16b,v10.16b,v11.16b,v12.16b,v13.16b,v14.16b,v15.16b,v16.16b,v17.16b,v18.16b,v19.16b,v20.16b,v21.16b,v22.16b,v23.16b,v24.16b,v25.16b,v26.16b,v27.16b,v28.16b,v29.16b,v30.16b
    orr v0.16b, v0.16b, \reg
    .endr
    umov x1, v0.d[0]
    umov x2, v0.d[1]
    orr x1, x1, x2
    cbnz x1, .L_el0_bad
    movi v0.4s, 0x44
    svc 0x9b
    b .L_el0_bad

.section .text
.global kernel_entry
.global el1_trap_dispatch
.balign 4

.macro fp_save_bank base, tmp
    stp q0, q1, [\base, 0]
    stp q2, q3, [\base, 32]
    stp q4, q5, [\base, 64]
    stp q6, q7, [\base, 96]
    stp q8, q9, [\base, 128]
    stp q10, q11, [\base, 160]
    stp q12, q13, [\base, 192]
    stp q14, q15, [\base, 224]
    stp q16, q17, [\base, 256]
    stp q18, q19, [\base, 288]
    stp q20, q21, [\base, 320]
    stp q22, q23, [\base, 352]
    stp q24, q25, [\base, 384]
    stp q26, q27, [\base, 416]
    stp q28, q29, [\base, 448]
    stp q30, q31, [\base, 480]
    mrs \tmp, fpsr
    str \tmp, [\base, 512]
    mrs \tmp, fpcr
    str \tmp, [\base, 520]
.endm

.macro fp_restore_bank base, tmp
    ldp q0, q1, [\base, 0]
    ldp q2, q3, [\base, 32]
    ldp q4, q5, [\base, 64]
    ldp q6, q7, [\base, 96]
    ldp q8, q9, [\base, 128]
    ldp q10, q11, [\base, 160]
    ldp q12, q13, [\base, 192]
    ldp q14, q15, [\base, 224]
    ldp q16, q17, [\base, 256]
    ldp q18, q19, [\base, 288]
    ldp q20, q21, [\base, 320]
    ldp q22, q23, [\base, 352]
    ldp q24, q25, [\base, 384]
    ldp q26, q27, [\base, 416]
    ldp q28, q29, [\base, 448]
    ldp q30, q31, [\base, 480]
    ldr \tmp, [\base, 512]
    msr fpsr, \tmp
    ldr \tmp, [\base, 520]
    msr fpcr, \tmp
    isb
.endm

.macro fp_zero_hw
    .irp reg, v0.2d,v1.2d,v2.2d,v3.2d,v4.2d,v5.2d,v6.2d,v7.2d,v8.2d,v9.2d,v10.2d,v11.2d,v12.2d,v13.2d,v14.2d,v15.2d,v16.2d,v17.2d,v18.2d,v19.2d,v20.2d,v21.2d,v22.2d,v23.2d,v24.2d,v25.2d,v26.2d,v27.2d,v28.2d,v29.2d,v30.2d,v31.2d
    movi \reg, 0
    .endr
    msr fpsr, xzr
    msr fpcr, xzr
    isb
.endm

uart_init:
    mov x9, 0x09000000
    movk x9, 0xFFFF, lsl 48
    movk x9, 0x8000, lsl 32
    str wzr, [x9, 0x30]
.L_uart_drain:
    ldr w10, [x9, 0x18]
    tbnz w10, 3, .L_uart_drain
    mov w10, 0x70
    str w10, [x9, 0x2c]
    mov w10, 0x301
    str w10, [x9, 0x30]
    ret

uart_puts:
    mov x9, 0x09000000
    movk x9, 0xFFFF, lsl 48
    movk x9, 0x8000, lsl 32
.L_puts_loop:
    ldrb w10, [x0], 1
    cbz w10, .L_puts_done
.L_puts_wait:
    ldr w11, [x9, 0x18]
    tbnz w11, 5, .L_puts_wait
    str w10, [x9, 0x00]
    b .L_puts_loop
.L_puts_done:
    ret

str_eq:
.L_streq_loop:
    ldrb w2, [x0], 1
    ldrb w3, [x1], 1
    cmp w2, w3
    b.ne .L_streq_ne
    cbnz w2, .L_streq_loop
    mov w0, 1
    ret
.L_streq_ne:
    mov w0, 0
    ret

fdt_parse_psci:
    stp x29, x30, [sp, -64]!
    mov x29, sp
    stp x19, x20, [sp, 16]
    stp x21, x22, [sp, 32]
    stp x23, x24, [sp, 48]

    ldr w19, [x0, 8]
    rev w19, w19
    add x19, x0, x19
    ldr w20, [x0, 12]
    rev w20, w20
    add x20, x0, x20
    ldr w21, [x0, 36]
    rev w21, w21
    add x21, x19, x21
    mov x22, 0
    mov x23, 0

.L_fdt_tok:
    cmp x19, x21
    b.hs .L_fdt_done
    ldr w24, [x19], 4
    rev w24, w24
    cmp w24, 1
    b.eq .L_fdt_begin
    cmp w24, 2
    b.eq .L_fdt_end
    cmp w24, 3
    b.eq .L_fdt_prop
    cmp w24, 4
    b.eq .L_fdt_tok
    cmp w24, 9
    b.eq .L_fdt_done
    b .L_fdt_done

.L_fdt_begin:
    add x22, x22, 1
    mov x0, x19
    cmp x22, 2
    b.ne .L_fdt_skip_name
    ldr x1, =str_psci
    bl str_eq
    cbz w0, .L_fdt_skip_name
    mov x23, 1
.L_fdt_skip_name:
    ldrb w2, [x19], 1
    cbnz w2, .L_fdt_skip_name
    add x19, x19, 3
    bic x19, x19, 3
    b .L_fdt_tok

.L_fdt_end:
    cmp x22, 2
    b.ne .L_fdt_end_dec
    mov x23, 0
.L_fdt_end_dec:
    sub x22, x22, 1
    b .L_fdt_tok

.L_fdt_prop:
    ldr w4, [x19], 4
    rev w4, w4
    ldr w5, [x19], 4
    rev w5, w5
    cbz x23, .L_fdt_prop_skip
    add x0, x20, x5
    ldr x1, =str_method
    bl str_eq
    cbz w0, .L_fdt_prop_skip
    mov x0, x19
    ldr x1, =str_smc
    bl str_eq
    cbz w0, .L_fdt_chk_hvc
    ldr x2, =psci_method
    mov x3, 2
    str x3, [x2]
    b .L_fdt_done
.L_fdt_chk_hvc:
    mov x0, x19
    ldr x1, =str_hvc
    bl str_eq
    cbz w0, .L_fdt_prop_skip
    ldr x2, =psci_method
    mov x3, 1
    str x3, [x2]
    b .L_fdt_done
.L_fdt_prop_skip:
    add x19, x19, x4
    add x19, x19, 3
    bic x19, x19, 3
    b .L_fdt_tok

.L_fdt_done:
    ldp x23, x24, [sp, 48]
    ldp x21, x22, [sp, 32]
    ldp x19, x20, [sp, 16]
    ldp x29, x30, [sp], 64
    ret

el1_trap_dispatch:
    cmp x1, 4
    b.eq .L_trap_el1_sync
    cmp x1, 8
    b.eq .L_trap_el0_sync
    b .L_trap_panic
.L_trap_el1_sync:
    ldr x2, [x0, 272]
    lsr x3, x2, 26
    and x3, x3, 0x3F
    cmp x3, 0x15
    b.ne .L_trap_panic
    mov x4, 0x1FFFFFF
    and x3, x2, x4
    cmp x3, 0x42
    b.ne .L_trap_panic
    ldr x2, =svc_trap_ok
    mov x3, 1
    str x3, [x2]
    ret
.L_trap_el0_sync:
    ldr x2, [x0, 248]
    movz x3, 0x2000
    movk x3, 0x0040, lsl 16
    cmp x2, x3
    b.ne .L_trap_panic
    ldr x2, [x0, 256]
    mov x3, 0x00400000
    cmp x2, x3
    b.lo .L_trap_panic
    add x3, x3, 0x1000
    cmp x2, x3
    b.hs .L_trap_panic
    ldr x2, [x0, 272]
    lsr x3, x2, 26
    and x3, x3, 0x3F
    cmp x3, 0x07
    b.eq .L_trap_el0_fp_asimd
    cmp x3, 0x15
    b.ne .L_trap_panic
    mov x4, 0x1FFFFFF
    and x3, x2, x4
    cmp x3, 0x99
    b.eq .L_trap_el0_svc99
    cmp x3, 0x9a
    b.eq .L_trap_el0_svc9a
    cmp x3, 0x9b
    b.eq .L_trap_el0_svc9b
    b .L_trap_panic

.L_trap_el0_svc99:
    ldr x2, [x0, 0]
    cmp x2, 0x42
    b.ne .L_trap_panic
    ldr x2, =el0_trap_ok
    mov x3, 1
    str x3, [x2]
    ldr x2, =el1_resume_pc
    ldr x2, [x2]
    str x2, [x0, 256]
    mov x2, 0x3c5
    str x2, [x0, 264]
    ret

.L_trap_el0_fp_asimd:
    ldr x2, =fp_active_dom
    ldr x2, [x2]
    cmp x2, 1
    b.eq .L_fp_trap_dom1
    cmp x2, 2
    b.eq .L_fp_trap_dom2
    b .L_trap_panic
.L_fp_trap_dom1:
    ldr x4, =fp_bank_dom1
    b .L_fp_trap_restore
.L_fp_trap_dom2:
    ldr x4, =fp_bank_dom2
.L_fp_trap_restore:
    ldr x2, =fp_trap_count
    ldr x3, [x2]
    add x3, x3, 1
    cmp x3, 16
    b.hi .L_trap_panic
    str x3, [x2]
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    bic x2, x2, x3
    movz x3, 0x0030, lsl 16
    orr x2, x2, x3
    msr cpacr_el1, x2
    isb
    fp_restore_bank x4, x3
    ret

.L_trap_el0_svc9a:
    ldr x2, =fp_active_dom
    ldr x2, [x2]
    cmp x2, 1
    b.ne .L_trap_panic
    ldr x2, =fp_trap_count
    ldr x2, [x2]
    cmp x2, 1
    b.lo .L_trap_panic
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    and x2, x2, x3
    movz x3, 0x0030, lsl 16
    cmp x2, x3
    b.ne .L_trap_panic
    ldr x4, =fp_bank_dom1
    fp_save_bank x4, x3
    ldr x2, =0x3333333333333333
    ldr x3, [x4, 32]
    cmp x3, x2
    b.ne .L_trap_panic
    ldr x3, [x4, 40]
    cmp x3, x2
    b.ne .L_trap_panic
    ldr x2, =0x5A5A5A5A5A5A5A5A
    ldr x3, [x4, 496]
    cmp x3, x2
    b.ne .L_trap_panic
    ldr x3, [x4, 504]
    cmp x3, x2
    b.ne .L_trap_panic
    movz x2, 0x0011
    movk x2, 0x0800, lsl 16
    ldr x3, [x4, 512]
    cmp x3, x2
    b.ne .L_trap_panic
    movz x2, 0x00C0, lsl 16
    ldr x3, [x4, 520]
    cmp x3, x2
    b.ne .L_trap_panic
    fp_zero_hw
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    bic x2, x2, x3
    msr cpacr_el1, x2
    isb
    ldr x2, =el1_resume_pc
    ldr x2, [x2]
    str x2, [x0, 256]
    mov x2, 0x3c5
    str x2, [x0, 264]
    ret

.L_trap_el0_svc9b:
    ldr x2, =fp_active_dom
    ldr x2, [x2]
    cmp x2, 2
    b.ne .L_trap_panic
    ldr x2, =fp_trap_count
    ldr x2, [x2]
    cmp x2, 2
    b.lo .L_trap_panic
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    and x2, x2, x3
    movz x3, 0x0030, lsl 16
    cmp x2, x3
    b.ne .L_trap_panic
    ldr x4, =fp_bank_dom2
    fp_save_bank x4, x3
    movz x2, 0x0044
    movk x2, 0x0044, lsl 32
    ldr x3, [x4, 0]
    cmp x3, x2
    b.ne .L_trap_panic
    ldr x3, [x4, 8]
    cmp x3, x2
    b.ne .L_trap_panic
    fp_zero_hw
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    bic x2, x2, x3
    msr cpacr_el1, x2
    isb
    ldr x2, =fp_selftest_ok
    mov x3, 1
    str x3, [x2]
    ldr x2, =el1_resume_pc
    ldr x2, [x2]
    str x2, [x0, 256]
    mov x2, 0x3c5
    str x2, [x0, 264]
    ret
.L_trap_panic:
    ldr x2, =svc_trap_ok
    mov x3, 2
    str x3, [x2]
    ldr x0, =msg_fail
    bl uart_puts
    b .L_poweroff

el0_rmode_selftest:
    stp x29, x30, [sp, -96]!
    mov x29, sp
    stp x19, x20, [sp, 16]
    stp x21, x22, [sp, 32]
    stp x23, x24, [sp, 48]
    stp x25, x26, [sp, 64]
    stp x27, x28, [sp, 80]

    ldr x10, =__user_pt_pool_start
    ldr x11, =__user_pt_pool_end
.L_zero_upt:
    cmp x10, x11
    b.hs .L_zero_upt_done
    stp xzr, xzr, [x10], 16
    b .L_zero_upt
.L_zero_upt_done:

    ldr x10, =__el0_stack_bottom
    ldr x11, =__el0_stack_top
.L_zero_ustk:
    cmp x10, x11
    b.hs .L_zero_ustk_done
    stp xzr, xzr, [x10], 16
    b .L_zero_ustk
.L_zero_ustk_done:

    mov x15, 0
    movk x15, 0x8000, lsl 32
    movk x15, 0xFFFF, lsl 48

    ldr x10, =__user_pt_pool_start
    add x11, x10, 0x1000
    add x12, x10, 0x2000
    add x13, x10, 0x3000

    sub x2, x11, x15
    orr x2, x2, 3
    str x2, [x10, 0]

    sub x2, x12, x15
    orr x2, x2, 3
    str x2, [x11, 0]

    sub x2, x13, x15
    orr x2, x2, 3
    str x2, [x12, 16]

    ldr x2, =__el0_code_start
    sub x2, x2, x15
    mov x3, 0x0FC3
    movk x3, 0x0020, lsl 48
    orr x2, x2, x3
    str x2, [x13, 0]

    ldr x2, =__el0_stack_bottom
    sub x2, x2, x15
    mov x3, 0x0F43
    movk x3, 0x0060, lsl 48
    orr x2, x2, x3
    str x2, [x13, 8]

    dsb ishst

    ldr x2, =el0_trap_ok
    str xzr, [x2]

    mov x2, sp
    ldr x3, =el1_resume_sp
    str x2, [x3]

    adr x2, .L_after_el0
    ldr x3, =el1_resume_pc
    str x2, [x3]

    sub x2, x10, x15
    mov x3, 1
    orr x2, x2, x3, lsl 48
    msr ttbr0_el1, x2

    mrs x2, tcr_el1
    bic x2, x2, 0x80
    msr tcr_el1, x2
    isb

    mov x2, 1
    lsl x2, x2, 48
    tlbi aside1is, x2
    dsb ish
    isb

    movz x2, 0x2000
    movk x2, 0x0040, lsl 16
    msr sp_el0, x2
    msr tpidr_el0, xzr
    mov x2, 0x00400000
    msr elr_el1, x2
    msr spsr_el1, xzr

    mov x0, xzr
    mov x1, xzr
    mov x2, xzr
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    mov x6, xzr
    mov x7, xzr
    mov x8, xzr
    mov x9, xzr
    mov x10, xzr
    mov x11, xzr
    mov x12, xzr
    mov x13, xzr
    mov x14, xzr
    mov x15, xzr
    mov x16, xzr
    mov x17, xzr
    mov x18, xzr
    mov x19, xzr
    mov x20, xzr
    mov x21, xzr
    mov x22, xzr
    mov x23, xzr
    mov x24, xzr
    mov x25, xzr
    mov x26, xzr
    mov x27, xzr
    mov x28, xzr
    mov x29, xzr
    mov x30, xzr
    isb
    eret

.L_after_el0:
    ldr x2, =el1_resume_sp
    ldr x2, [x2]
    mov sp, x2

    mrs x2, tcr_el1
    orr x2, x2, 0x80
    msr tcr_el1, x2
    isb
    msr ttbr0_el1, xzr
    isb

    mov x2, 1
    lsl x2, x2, 48
    tlbi aside1is, x2
    dsb ish
    isb

    ldr x2, =el0_trap_ok
    ldr x0, [x2]
    cmp x0, 1
    cset w0, eq

    ldp x27, x28, [sp, 80]
    ldp x25, x26, [sp, 64]
    ldp x23, x24, [sp, 48]
    ldp x21, x22, [sp, 32]
    ldp x19, x20, [sp, 16]
    ldp x29, x30, [sp], 96
    ret

el0_lazy_fp_selftest:
    stp x29, x30, [sp, -96]!
    mov x29, sp
    stp x19, x20, [sp, 16]
    stp x21, x22, [sp, 32]
    stp x23, x24, [sp, 48]
    stp x25, x26, [sp, 64]
    stp x27, x28, [sp, 80]

    ldr x10, =__user_pt_pool_start
    ldr x11, =__user_pt_pool_end
.L_fp_zero_upt:
    cmp x10, x11
    b.hs .L_fp_zero_upt_done
    stp xzr, xzr, [x10], 16
    b .L_fp_zero_upt
.L_fp_zero_upt_done:

    ldr x10, =__el0_stack_bottom
    ldr x11, =__el0_stack_top
.L_fp_zero_ustk:
    cmp x10, x11
    b.hs .L_fp_zero_ustk_done
    stp xzr, xzr, [x10], 16
    b .L_fp_zero_ustk
.L_fp_zero_ustk_done:

    ldr x10, =fp_bank_dom1
    add x11, x10, 544
.L_fp_zero_b1:
    cmp x10, x11
    b.hs .L_fp_zero_b1_done
    stp xzr, xzr, [x10], 16
    b .L_fp_zero_b1
.L_fp_zero_b1_done:

    ldr x10, =fp_bank_dom2
    add x11, x10, 544
.L_fp_zero_b2:
    cmp x10, x11
    b.hs .L_fp_zero_b2_done
    stp xzr, xzr, [x10], 16
    b .L_fp_zero_b2
.L_fp_zero_b2_done:

    ldr x2, =fp_trap_count
    str xzr, [x2]
    ldr x2, =fp_active_dom
    str xzr, [x2]
    ldr x2, =fp_selftest_ok
    str xzr, [x2]

    mov x15, 0
    movk x15, 0x8000, lsl 32
    movk x15, 0xFFFF, lsl 48

    ldr x10, =__user_pt_pool_start
    add x11, x10, 0x1000
    add x12, x10, 0x2000
    add x13, x10, 0x3000

    sub x2, x11, x15
    orr x2, x2, 3
    str x2, [x10, 0]

    sub x2, x12, x15
    orr x2, x2, 3
    str x2, [x11, 0]

    sub x2, x13, x15
    orr x2, x2, 3
    str x2, [x12, 16]

    ldr x2, =__el0_code_start
    sub x2, x2, x15
    mov x3, 0x0FC3
    movk x3, 0x0020, lsl 48
    orr x2, x2, x3
    str x2, [x13, 0]

    ldr x2, =__el0_stack_bottom
    sub x2, x2, x15
    mov x3, 0x0F43
    movk x3, 0x0060, lsl 48
    orr x2, x2, x3
    str x2, [x13, 8]

    dsb ishst

    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    bic x2, x2, x3
    movz x3, 0x0030, lsl 16
    orr x2, x2, x3
    msr cpacr_el1, x2
    isb
    fp_zero_hw
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    bic x2, x2, x3
    msr cpacr_el1, x2
    isb

    ldr x2, =fp_active_dom
    mov x3, 1
    str x3, [x2]

    mov x2, sp
    ldr x3, =el1_resume_sp
    str x2, [x3]

    adr x2, .L_fp_after_dom1
    ldr x3, =el1_resume_pc
    str x2, [x3]

    sub x2, x10, x15
    mov x3, 2
    orr x2, x2, x3, lsl 48
    msr ttbr0_el1, x2

    mrs x2, tcr_el1
    bic x2, x2, 0x80
    msr tcr_el1, x2
    isb

    mov x2, 2
    lsl x2, x2, 48
    tlbi aside1is, x2
    dsb ish
    isb

    movz x2, 0x2000
    movk x2, 0x0040, lsl 16
    msr sp_el0, x2
    msr tpidr_el0, xzr
    ldr x2, =el0_fp_dom1_stub
    ldr x3, =__el0_code_start
    sub x2, x2, x3
    add x2, x2, 0x00400000
    msr elr_el1, x2
    msr spsr_el1, xzr

    mov x0, xzr
    mov x1, xzr
    mov x2, xzr
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    mov x6, xzr
    mov x7, xzr
    mov x8, xzr
    mov x9, xzr
    mov x10, xzr
    mov x11, xzr
    mov x12, xzr
    mov x13, xzr
    mov x14, xzr
    mov x15, xzr
    mov x16, xzr
    mov x17, xzr
    mov x18, xzr
    mov x19, xzr
    mov x20, xzr
    mov x21, xzr
    mov x22, xzr
    mov x23, xzr
    mov x24, xzr
    mov x25, xzr
    mov x26, xzr
    mov x27, xzr
    mov x28, xzr
    mov x29, xzr
    mov x30, xzr
    isb
    eret

.L_fp_after_dom1:
    ldr x2, =el1_resume_sp
    ldr x2, [x2]
    mov sp, x2

    mov w0, 0
    ldr x2, =fp_trap_count
    ldr x2, [x2]
    cmp x2, 1
    b.ne .L_fp_cleanup

    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    tst x2, x3
    b.ne .L_fp_cleanup

    ldr x2, =fp_active_dom
    mov x3, 2
    str x3, [x2]

    adr x2, .L_fp_after_dom2
    ldr x3, =el1_resume_pc
    str x2, [x3]

    mov x15, 0
    movk x15, 0x8000, lsl 32
    movk x15, 0xFFFF, lsl 48
    ldr x10, =__user_pt_pool_start
    sub x2, x10, x15
    mov x3, 3
    orr x2, x2, x3, lsl 48
    msr ttbr0_el1, x2
    isb

    mov x2, 3
    lsl x2, x2, 48
    tlbi aside1is, x2
    dsb ish
    isb

    movz x2, 0x2000
    movk x2, 0x0040, lsl 16
    msr sp_el0, x2
    msr tpidr_el0, xzr
    ldr x2, =el0_fp_dom2_stub
    ldr x3, =__el0_code_start
    sub x2, x2, x3
    add x2, x2, 0x00400000
    msr elr_el1, x2
    msr spsr_el1, xzr

    mov x0, xzr
    mov x1, xzr
    mov x2, xzr
    mov x3, xzr
    mov x4, xzr
    mov x5, xzr
    mov x6, xzr
    mov x7, xzr
    mov x8, xzr
    mov x9, xzr
    mov x10, xzr
    mov x11, xzr
    mov x12, xzr
    mov x13, xzr
    mov x14, xzr
    mov x15, xzr
    mov x16, xzr
    mov x17, xzr
    mov x18, xzr
    mov x19, xzr
    mov x20, xzr
    mov x21, xzr
    mov x22, xzr
    mov x23, xzr
    mov x24, xzr
    mov x25, xzr
    mov x26, xzr
    mov x27, xzr
    mov x28, xzr
    mov x29, xzr
    mov x30, xzr
    isb
    eret

.L_fp_after_dom2:
    ldr x2, =el1_resume_sp
    ldr x2, [x2]
    mov sp, x2

    mov w0, 0
    ldr x2, =fp_selftest_ok
    ldr x2, [x2]
    cmp x2, 1
    b.ne .L_fp_cleanup
    ldr x2, =fp_trap_count
    ldr x2, [x2]
    cmp x2, 2
    b.lo .L_fp_cleanup
    mrs x2, cpacr_el1
    movz x3, 0x0033, lsl 16
    tst x2, x3
    b.ne .L_fp_cleanup
    ldr x4, =fp_bank_dom1
    ldr x2, =0x3333333333333333
    ldr x3, [x4, 32]
    cmp x3, x2
    b.ne .L_fp_cleanup
    mov w0, 1

.L_fp_cleanup:
    mrs x2, tcr_el1
    orr x2, x2, 0x80
    msr tcr_el1, x2
    isb
    msr ttbr0_el1, xzr
    isb
    mov x2, 2
    lsl x2, x2, 48
    tlbi aside1is, x2
    mov x2, 3
    lsl x2, x2, 48
    tlbi aside1is, x2
    dsb ish
    isb

    ldp x27, x28, [sp, 80]
    ldp x25, x26, [sp, 64]
    ldp x23, x24, [sp, 48]
    ldp x21, x22, [sp, 32]
    ldp x19, x20, [sp, 16]
    ldp x29, x30, [sp], 96
    ret

.balign 4
.global secondary_phys_entry
secondary_phys_entry:
    mrs x19, mpidr_el1
    mov x3, 0x00FFFFFF
    movk x3, 0x00FF, lsl 32
    and x19, x19, x3
    cmp x19, 1
    b.lo .L_sec_park
    cmp x19, 3
    b.hi .L_sec_park
    mrs x20, currentel
    lsr x20, x20, 2
    cmp x20, 2
    b.eq .L_sec_from_el2
    cmp x20, 1
    b.eq .L_sec_at_el1
    b .L_sec_park

.L_sec_from_el2:
    mov x2, 0x80000000
    msr hcr_el2, x2
    msr hstr_el2, xzr
    msr mdcr_el2, xzr
    mov x2, 3
    msr cnthctl_el2, x2
    msr cntvoff_el2, xzr
    msr cptr_el2, xzr
    mrs x2, mpidr_el1
    msr vmpidr_el2, x2
    mrs x2, midr_el1
    msr vpidr_el2, x2

    mrs x2, id_aa64pfr0_el1
    ubfx x2, x2, 24, 4
    cbz x2, .L_sec_no_gic
    mrs x2, s3_4_c12_c9_5
    orr x2, x2, 1
    orr x2, x2, 8
    msr s3_4_c12_c9_5, x2
.L_sec_no_gic:

    mov x2, 0x0800
    movk x2, 0x3050, lsl 16
    msr sctlr_el1, x2

    cmp x19, 1
    b.lo .L_sec_park
    cmp x19, 3
    b.hi .L_sec_park
    sub x3, x19, 1
    mov x4, 0x5000
    mul x3, x3, x4
    adrp x2, __sec_stack_top1
    add x2, x2, :lo12:__sec_stack_top1
    add x2, x2, x3
    msr sp_el1, x2

    adr x2, .L_sec_at_el1
    msr elr_el2, x2
    mov x2, 0x3c5
    msr spsr_el2, x2
    isb
    eret

.L_sec_at_el1:
    msr daifset, 15
    mrs x2, id_aa64mmfr0_el1
    ubfx x3, x2, 28, 4
    cmp x3, 1
    b.hi .L_sec_park
    cmp x19, 1
    b.lo .L_sec_park
    cmp x19, 3
    b.hi .L_sec_park

    mrs x2, cpacr_el1
    mov x3, 0x03330000
    bic x2, x2, x3
    msr cpacr_el1, x2
    isb

    adrp x10, __pt_pool_start
    add x10, x10, :lo12:__pt_pool_start
    add x12, x10, 0x2000

    mov x2, 0x44FF
    msr mair_el1, x2

    mrs x2, id_aa64mmfr0_el1
    and x2, x2, 0xF
    cmp x2, 5
    b.ls .L_sec_ips_ok
    mov x2, 5
.L_sec_ips_ok:
    mov x3, 0x3510
    movk x3, 0xB510, lsl 16
    orr x3, x3, x2, lsl 32
    msr tcr_el1, x3

    msr ttbr0_el1, x10
    msr ttbr1_el1, x12

    ic iallu
    dsb ishst
    tlbi vmalle1is
    dsb ish
    isb

    mov x2, 0x0800
    movk x2, 0x3050, lsl 16
    mrs x3, id_aa64mmfr1_el1
    ubfx x3, x3, 20, 4
    cbnz x3, .L_sec_has_pan
    orr x2, x2, 0x00800000
.L_sec_has_pan:
    mov x3, 0x101D
    movk x3, 0x0008, lsl 16
    orr x2, x2, x3
    msr sctlr_el1, x2
    isb

    ldr x2, =.L_sec_high_half
    br x2

.L_sec_high_half:
    mrs x2, tcr_el1
    orr x2, x2, 0x80
    msr tcr_el1, x2
    isb
    msr ttbr0_el1, xzr
    isb
    tlbi vmalle1is
    dsb ish
    isb

    ldr x2, =__vectors_base
    msr vbar_el1, x2
    isb

    sub x3, x19, 1
    lsl x4, x3, 12
    ldr x2, =__percpu123_base
    add x2, x2, x4
    msr tpidr_el1, x2
    str x19, [x2]

    mov x4, 0x5000
    mul x3, x3, x4
    ldr x2, =__sec_stack_top1
    add x2, x2, x3
    mov sp, x2

    ldr x2, =smp_online_count
.L_sec_inc_retry:
    ldaxr x3, [x2]
    add x3, x3, 1
    stlxr w4, x3, [x2]
    cbnz w4, .L_sec_inc_retry
    dsb sy
    sev

.L_sec_park:
    wfi
    b .L_sec_park

smp_bringup_selftest:
    stp x29, x30, [sp, -48]!
    mov x29, sp
    stp x19, x20, [sp, 16]
    stp x21, x22, [sp, 32]
    mov x20, x0

    cmp x20, 3
    b.ne .L_smp_do_bringup
    ldr x0, =msg_smp_skip_el3
    bl uart_puts
    mov w0, 1
    b .L_smp_ret

.L_smp_do_bringup:
    ldr x2, =__percpu123_base
    ldr x3, =__percpu123_end
.L_zero_percpu123:
    cmp x2, x3
    b.hs .L_zero_percpu123_done
    stp xzr, xzr, [x2], 16
    b .L_zero_percpu123
.L_zero_percpu123_done:

    ldr x2, =smp_online_count
    mov x3, 1
    stlr x3, [x2]

    mov x15, 0
    movk x15, 0x8000, lsl 32
    movk x15, 0xFFFF, lsl 48
    ldr x22, =secondary_phys_entry
    sub x22, x22, x15

    mov x19, 1
.L_smp_on_loop:
    movz w0, 0x0003
    movk w0, 0xC400, lsl 16
    mov x1, x19
    mov x2, x22
    mov x3, x19
    ldr x4, =psci_method
    ldr x4, [x4]
    cmp x4, 2
    b.eq .L_smp_call_smc
    cmp x4, 1
    b.eq .L_smp_call_hvc
    cmp x20, 2
    b.eq .L_smp_call_smc
.L_smp_call_hvc:
    hvc 0
    b .L_smp_call_done
.L_smp_call_smc:
    smc 0
.L_smp_call_done:
    cmp w0, 0
    b.eq .L_smp_next_cpu
    cmp x19, 1
    b.ne .L_smp_fail
    cmn w0, 2
    b.eq .L_smp_single
    b .L_smp_fail
.L_smp_next_cpu:
    add x19, x19, 1
    cmp x19, 4
    b.lo .L_smp_on_loop

    mrs x21, cntpct_el0
    mrs x22, cntfrq_el0
    lsl x22, x22, 2
    add x21, x21, x22
.L_smp_wait_all:
    ldr x2, =smp_online_count
    ldar x3, [x2]
    cmp x3, 4
    b.eq .L_smp_4cpu_ok
    mrs x4, cntpct_el0
    cmp x4, x21
    b.hs .L_smp_fail
    yield
    b .L_smp_wait_all

.L_smp_4cpu_ok:
    ldr x2, =__percpu123_base
    ldr x3, [x2, 0]
    cmp x3, 1
    b.ne .L_smp_fail
    ldr x3, [x2, 0x1000]
    cmp x3, 2
    b.ne .L_smp_fail
    ldr x3, [x2, 0x2000]
    cmp x3, 3
    b.ne .L_smp_fail
    ldr x0, =msg_smp_4_ok
    bl uart_puts
    mov w0, 1
    b .L_smp_ret

.L_smp_single:
    ldr x0, =msg_smp_1_ok
    bl uart_puts
    mov w0, 1
    b .L_smp_ret

.L_smp_fail:
    mov w0, 0

.L_smp_ret:
    ldp x21, x22, [sp, 32]
    ldp x19, x20, [sp, 16]
    ldp x29, x30, [sp], 48
    ret

kernel_entry:
    stp x29, x30, [sp, -32]!
    mov x29, sp
    stp x19, x20, [sp, 16]
    mov x19, x0
    mov x20, x1
    ldr x2, =saved_boot_el
    str x20, [x2]

    bl uart_init

    adr x0, kernel_entry
    lsr x1, x0, 48
    mov x2, 0xFFFF
    cmp x1, x2
    b.ne .L_fail
    ldr x0, =msg_hh_ok
    bl uart_puts

    mrs x0, vbar_el1
    tst x0, 2047
    b.ne .L_fail
    lsr x1, x0, 48
    mov x2, 0xFFFF
    cmp x1, x2
    b.ne .L_fail
    ldr x0, =msg_vbar_ok
    bl uart_puts

    cmp x20, 3
    b.eq .L_print_el3
    cmp x20, 2
    b.eq .L_print_el2
    cmp x20, 1
    b.eq .L_print_el1
    b .L_fail
.L_print_el3:
    ldr x0, =msg_el3_ok
    bl uart_puts
    b .L_chk_data
.L_print_el2:
    ldr x0, =msg_el2_ok
    bl uart_puts
    b .L_chk_data
.L_print_el1:
    ldr x0, =msg_el1_ok
    bl uart_puts

.L_chk_data:
    ldr x0, =boot_data_magic
    ldr x1, [x0]
    ldr x2, =0x42524143454f5331
    cmp x1, x2
    b.ne .L_fail
    ldr x0, =msg_data_ok
    bl uart_puts

.L_chk_dtb:
    mov x4, x19
    cbnz x4, .L_chk_dtb_bounds
    mov x4, 0x40000000
.L_chk_dtb_bounds:
    mov x5, 0x40000000
    cmp x4, x5
    b.lo .L_dtb_bad_or_none
    mov x5, 0x0000
    movk x5, 0x0080, lsl 32
    cmp x4, x5
    b.hs .L_dtb_bad_or_none
    tst x4, 7
    b.ne .L_dtb_bad_or_none
    mov x1, 0x0000
    movk x1, 0x8000, lsl 32
    movk x1, 0xFFFF, lsl 48
    orr x0, x4, x1
    ldr w2, [x0]
    rev w2, w2
    ldr w3, =0xd00dfeed
    cmp w2, w3
    b.ne .L_dtb_bad_or_none

    ldr w2, [x0, 4]
    rev w2, w2
    cmp w2, 40
    b.lo .L_fail
    ldr w3, [x0, 20]
    rev w3, w3
    cmp w3, 17
    b.lo .L_fail
    ldr w5, [x0, 8]
    rev w5, w5
    ldr w6, [x0, 36]
    rev w6, w6
    adds x7, x5, x6
    b.cs .L_fail
    cmp x7, x2
    b.hi .L_fail
    ldr w5, [x0, 12]
    rev w5, w5
    ldr w6, [x0, 32]
    rev w6, w6
    adds x7, x5, x6
    b.cs .L_fail
    cmp x7, x2
    b.hi .L_fail

    ldr x5, =__boot_phys_base
    cmp x4, x5
    b.hs .L_dtb_hdr_ok
    adds x7, x4, x2
    b.cs .L_fail
    cmp x7, x5
    b.hi .L_fail
.L_dtb_hdr_ok:
    bl fdt_parse_psci
    ldr x0, =msg_dtb_ok
    bl uart_puts
    b .L_chk_gic

.L_dtb_bad_or_none:
    cbnz x19, .L_fail
    ldr x0, =msg_dtb_none
    bl uart_puts

.L_chk_gic:
    movz x0, 0x0004
    movk x0, 0x0800, lsl 16
    movk x0, 0x8000, lsl 32
    movk x0, 0xFFFF, lsl 48
    ldr w1, [x0]
    cbz w1, .L_fail
    cmp w1, -1
    b.eq .L_fail
    ldr x0, =msg_gic_ok
    bl uart_puts

    movz x0, 0x0000
    movk x0, 0x0905, lsl 16
    movk x0, 0x8000, lsl 32
    movk x0, 0xFFFF, lsl 48
    ldr w1, [x0]
    cbz w1, .L_fail
    cmp w1, -1
    b.eq .L_fail
    ldr x0, =msg_smmu_ok
    bl uart_puts

    svc 0x42

    ldr x0, =svc_trap_ok
    ldr x1, [x0]
    cmp x1, 1
    b.ne .L_fail
    ldr x0, =msg_svc_ok
    bl uart_puts

    bl el0_rmode_selftest
    cbz w0, .L_fail
    ldr x0, =msg_el0_ok
    bl uart_puts

    bl el0_lazy_fp_selftest
    cbz w0, .L_fail
    ldr x0, =msg_fp_ok
    bl uart_puts

    mov x0, x20
    bl smp_bringup_selftest
    cbz w0, .L_fail

    ldr x0, =msg_all_ok
    bl uart_puts
    b .L_poweroff

.L_fail:
    ldr x0, =msg_fail
    bl uart_puts

.L_poweroff:
    movz w0, 0x0008
    movk w0, 0x8400, lsl 16
    mov x1, xzr
    mov x2, xzr
    mov x3, xzr
    ldr x4, =psci_method
    ldr x4, [x4]
    cmp x4, 2
    b.eq .L_poweroff_smc
    cmp x4, 1
    b.eq .L_poweroff_hvc
    ldr x5, =saved_boot_el
    ldr x5, [x5]
    cmp x5, 3
    b.eq .L_wfi_loop
    cmp x5, 2
    b.eq .L_poweroff_smc
.L_poweroff_hvc:
    hvc 0
    b .L_wfi_loop
.L_poweroff_smc:
    smc 0
.L_wfi_loop:
    wfi
    b .L_wfi_loop
