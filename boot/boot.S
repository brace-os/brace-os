.section .text.boot, "ax", %progbits
.global _start
.balign 4

_start:
    mov x19, x0
    mrs x2, mpidr_el1
    mov x3, 0x00FFFFFF
    movk x3, 0x00FF, lsl 32
    and x2, x2, x3
    cbnz x2, .L_park
    mrs x20, currentel
    lsr x20, x20, 2

    cmp x20, 3
    b.eq .L_from_el3
    cmp x20, 2
    b.eq .L_from_el2
    cmp x20, 1
    b.eq .L_at_el1
    b .L_park

.L_from_el3:
    msr cptr_el3, xzr
    msr mdcr_el3, xzr
    mrs x2, id_aa64pfr0_el1
    ubfx x2, x2, 8, 4
    cbz x2, .L_el3_to_el1
    mov x2, 0x531
    msr scr_el3, x2
    adr x2, .L_from_el2
    msr elr_el3, x2
    mov x2, 0x3c9
    msr spsr_el3, x2
    isb
    eret

.L_el3_to_el1:
    mov x2, 0x431
    msr scr_el3, x2
    mov x2, 0x0800
    movk x2, 0x3050, lsl 16
    msr sctlr_el1, x2
    adrp x2, __stack_top
    add x2, x2, :lo12:__stack_top
    msr sp_el1, x2
    adr x2, .L_at_el1
    msr elr_el3, x2
    mov x2, 0x3c5
    msr spsr_el3, x2
    isb
    eret

.L_from_el2:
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
    cbz x2, .L_el2_no_gic
    mrs x2, s3_4_c12_c9_5
    orr x2, x2, 1
    orr x2, x2, 8
    msr s3_4_c12_c9_5, x2
.L_el2_no_gic:

    mov x2, 0x0800
    movk x2, 0x3050, lsl 16
    msr sctlr_el1, x2

    adrp x2, __stack_top
    add x2, x2, :lo12:__stack_top
    msr sp_el1, x2

    adr x2, .L_at_el1
    msr elr_el2, x2
    mov x2, 0x3c5
    msr spsr_el2, x2
    isb
    eret

.L_at_el1:
    msr daifset, 15

    mrs x2, id_aa64mmfr0_el1
    ubfx x3, x2, 28, 4
    cmp x3, 1
    b.hi .L_park

    mrs x2, cpacr_el1
    mov x3, 0x03330000
    bic x2, x2, x3
    msr cpacr_el1, x2
    isb

    adrp x2, __stack_top
    add x2, x2, :lo12:__stack_top
    mov sp, x2

    adrp x10, __pt_pool_start
    add x10, x10, :lo12:__pt_pool_start
    adrp x11, __pt_pool_end
    add x11, x11, :lo12:__pt_pool_end
.L_zero_pt:
    cmp x10, x11
    b.hs .L_zero_pt_done
    stp xzr, xzr, [x10], 16
    b .L_zero_pt
.L_zero_pt_done:

    adrp x10, __pt_pool_start
    add x10, x10, :lo12:__pt_pool_start
    add x11, x10, 0x1000
    add x12, x10, 0x2000
    add x13, x10, 0x3000
    add x14, x10, 0x4000
    add x15, x10, 0x5000
    add x16, x10, 0x6000

    orr x2, x11, 3
    str x2, [x10, 0]
    orr x2, x14, 3
    str x2, [x11, 0]
    orr x2, x15, 3
    str x2, [x11, 8]

    orr x2, x13, 3
    str x2, [x12, 2048]
    orr x2, x14, 3
    str x2, [x13, 0]
    orr x2, x15, 3
    str x2, [x13, 8]

    cbz x19, .L_no_extra_dtb
    lsr x2, x19, 30
    cmp x2, 2
    b.lo .L_no_extra_dtb
    cmp x2, 512
    b.hs .L_no_extra_dtb
    lsl x3, x2, 30
    mov x4, 0x00000701
    movk x4, 0x0060, lsl 48
    orr x3, x3, x4
    str x3, [x13, x2, lsl 3]
.L_no_extra_dtb:

    mov x3, 0x08000000
    mov x4, 0x00000409
    movk x4, 0x0060, lsl 48
    mov x5, 64
.L_map_mmio:
    orr x6, x3, x4
    str x6, [x14, x5, lsl 3]
    add x3, x3, 0x200000
    add x5, x5, 1
    cmp x5, 128
    b.lo .L_map_mmio

    orr x2, x16, 3
    str x2, [x15, 0]

    mov x3, 0x40200000
    mov x4, 0x00000701
    movk x4, 0x0060, lsl 48
    mov x5, 1
.L_map_ram:
    orr x6, x3, x4
    str x6, [x15, x5, lsl 3]
    add x3, x3, 0x200000
    add x5, x5, 1
    cmp x5, 512
    b.lo .L_map_ram

    adrp x21, __rx_start
    add x21, x21, :lo12:__rx_start
    adrp x22, __rx_end
    add x22, x22, :lo12:__rx_end
    adrp x23, __ro_start
    add x23, x23, :lo12:__ro_start
    adrp x24, __ro_end
    add x24, x24, :lo12:__ro_end
    adrp x25, __rw_start
    add x25, x25, :lo12:__rw_start
    adrp x26, __rw_end
    add x26, x26, :lo12:__rw_end
    adrp x7, __pt_pool_start
    add x7, x7, :lo12:__pt_pool_start
    adrp x8, __pt_pool_end
    add x8, x8, :lo12:__pt_pool_end
    adrp x9, __stack_guard
    add x9, x9, :lo12:__stack_guard
    adrp x17, __sec_stack_guard1
    add x17, x17, :lo12:__sec_stack_guard1
    adrp x18, __el0_code_start
    add x18, x18, :lo12:__el0_code_start

    mov x27, 0x00000783
    movk x27, 0x0040, lsl 48
    mov x28, 0x00000783
    movk x28, 0x0060, lsl 48
    mov x29, 0x00000703
    movk x29, 0x0060, lsl 48

    lsr x3, x21, 21
    lsl x3, x3, 21
    mov x5, 0
.L_map_l3:
    mov x4, 0
    cmp x3, x21
    b.hs .L_chk_rx
    mov x4, x28
    b .L_write_l3
.L_chk_rx:
    cmp x3, x22
    b.hs .L_chk_ro
    cmp x3, x18
    csel x4, x28, x27, eq
    b .L_write_l3
.L_chk_ro:
    cmp x3, x23
    b.lo .L_write_l3
    cmp x3, x24
    b.hs .L_chk_rw
    mov x4, x28
    b .L_write_l3
.L_chk_rw:
    cmp x3, x25
    b.lo .L_write_l3
    cmp x3, x26
    b.hs .L_write_l3
    cmp x3, x7
    b.lo .L_rw_chk_guard
    cmp x3, x8
    b.hs .L_rw_chk_guard
    mov x4, x28
    b .L_write_l3
.L_rw_chk_guard:
    cmp x3, x9
    b.eq .L_write_l3
    sub x6, x3, x17
    cbz x6, .L_write_l3
    cmp x6, 0x5000
    b.eq .L_write_l3
    cmp x6, 0xa000
    b.eq .L_write_l3
.L_rw_map:
    mov x4, x29
.L_write_l3:
    cbz x4, .L_write_unmapped
    orr x6, x3, x4
    str x6, [x16, x5, lsl 3]
    b .L_l3_next
.L_write_unmapped:
    str xzr, [x16, x5, lsl 3]
.L_l3_next:
    add x3, x3, 0x1000
    add x5, x5, 1
    cmp x5, 512
    b.lo .L_map_l3

    mov x2, 0x44FF
    msr mair_el1, x2

    mrs x2, id_aa64mmfr0_el1
    and x2, x2, 0xF
    cmp x2, 5
    b.ls .L_ips_ok
    mov x2, 5
.L_ips_ok:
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
    cbnz x3, .L_has_pan
    orr x2, x2, 0x00800000
.L_has_pan:
    mov x3, 0x101D
    movk x3, 0x0008, lsl 16
    orr x2, x2, x3
    msr sctlr_el1, x2
    isb

    ldr x2, =.L_high_half
    br x2

.L_high_half:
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

    ldr x2, =__percpu0_base
    ldr x3, =__percpu0_end
.L_zero_percpu:
    cmp x2, x3
    b.hs .L_zero_percpu_done
    stp xzr, xzr, [x2], 16
    b .L_zero_percpu
.L_zero_percpu_done:
    ldr x2, =__percpu0_base
    msr tpidr_el1, x2

    ldr x2, =__bss_start
    ldr x3, =__bss_end
.L_zero_bss:
    cmp x2, x3
    b.hs .L_zero_bss_done
    stp xzr, xzr, [x2], 16
    b .L_zero_bss
.L_zero_bss_done:

    ldr x2, =__stack_top
    mov sp, x2

    mov x0, x19
    mov x1, x20
    bl kernel_entry

.L_park:
    wfi
    b .L_park
