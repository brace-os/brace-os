.section .text.boot, "ax"
.global _start

.equ PL011_BASE,       0x09000000
.equ PL011_DR,         0x00
.equ PL011_FR,         0x18
.equ FW_CFG_BASE,      0x09020000
.equ FW_CFG_DMA,       0x10
.equ SMMUV3_BASE,      0x09050000
.equ SMMUV3_IDR0,      0x00
.equ SMMUV3_IDR1,      0x04
.equ SMMUV3_CR0,       0x20
.equ SMMUV3_CR0ACK,    0x24
.equ SMMUV3_GBPA,      0x44
.equ SMMUV3_GERROR,    0x60
.equ SMMUV3_GERRORN,   0x64
.equ SMMUV3_STR_BASE,  0x80
.equ SMMUV3_STR_CFG,   0x88
.equ SMMUV3_CMDQ_BASE, 0x90
.equ SMMUV3_CMDQ_PROD, 0x98
.equ SMMUV3_CMDQ_CONS, 0x9c
.equ SMMUV3_EVTQ_BASE, 0xa0
.equ SMMUV3_EVTQ_PROD, 0xa8
.equ SMMUV3_EVTQ_CONS, 0xac
.equ ECAM_BASE,        0x4010000000
.equ BAR_START,        0x10000000
.equ BAR_LIMIT,        0x3ef00000
.equ FB_BASE,          0x44000000
.equ FB_WIDTH,         1080
.equ FB_HEIGHT,        2400
.equ FB_STRIDE,        4320
.equ FB_BYTES,         10368000
.equ FB_XRGB8888,      0x34325258
.equ PSCI_SYSTEM_OFF,  0x84000008

.equ FW_CFG_SIGNATURE, 0x0000
.equ FW_CFG_FILE_DIR,  0x0019
.equ FW_CFG_DMA_READ,  0x02
.equ FW_CFG_DMA_SEL,   0x08
.equ FW_CFG_DMA_WRITE, 0x10
.equ FW_CFG_MAX_FILES, 4096

.equ VIRTIO_CAP_COMMON, 1
.equ VIRTIO_CAP_NOTIFY, 2
.equ VIRTIO_COMMON_MIN, 0x18
.equ VIRTIO_NOTIFY_MIN, 0x02

_start:
    mov     x20, x0
    mrs     x0, mpidr_el1
    ldr     x1, =0x000000ff00ffffff
    tst     x0, x1
    b.ne    .L_park

    mrs     x19, CurrentEL
    lsr     x19, x19, #2
    and     x19, x19, #3
    cmp     x19, #2
    b.ne    .L_el1_entry

    adrp    x0, vectors_el2
    add     x0, x0, :lo12:vectors_el2
    msr     vbar_el2, x0

    mov     x0, #(1 << 31)
    mov     x1, #(1 << 56)
    orr     x0, x0, x1
    msr     hcr_el2, x0
    msr     cptr_el2, xzr
    msr     hstr_el2, xzr
    mov     x0, #3
    msr     cnthctl_el2, x0
    msr     cntvoff_el2, xzr
    msr     sctlr_el1, xzr
    mov     x0, #0x3c5
    msr     spsr_el2, x0
    adrp    x0, .L_el1_entry
    add     x0, x0, :lo12:.L_el1_entry
    msr     elr_el2, x0
    isb
    eret

.L_el1_entry:
    adrp    x0, __bss_start
    add     x0, x0, :lo12:__bss_start
    adrp    x1, __bss_end
    add     x1, x1, :lo12:__bss_end
.L_zero_bss:
    cmp     x0, x1
    b.hs    .L_zero_mte_init
    stp     xzr, xzr, [x0], #16
    b       .L_zero_bss

.L_zero_mte_init:
    adrp    x0, __mte_block_start
    add     x0, x0, :lo12:__mte_block_start
    adrp    x1, __mte_block_end
    add     x1, x1, :lo12:__mte_block_end
.L_zero_mte:
    cmp     x0, x1
    b.hs    .L_zero_done
    stp     xzr, xzr, [x0], #16
    b       .L_zero_mte
.L_zero_done:

    adrp    x0, __stack_top
    add     x0, x0, :lo12:__stack_top
    mov     sp, x0

    adrp    x0, g_boot_el
    add     x0, x0, :lo12:g_boot_el
    str     w19, [x0]

    adrp    x0, g_entry_x0
    add     x0, x0, :lo12:g_entry_x0
    str     x20, [x0]

    adrp    x0, vectors_el1
    add     x0, x0, :lo12:vectors_el1
    msr     vbar_el1, x0

    mov     x0, #0x00330000
    msr     cpacr_el1, x0
    isb

    bl      check_armv92_parity
    cbnz    x0, .L_fail_parity

    bl      check_mte_fault
    cbnz    x0, .L_fail_mte

    bl      check_ramfb_fwcfg
    cbnz    x0, .L_fail_ramfb

    bl      check_pcie_devices
    cbnz    x0, .L_fail_pcie

    bl      check_smmuv3
    cbnz    x0, .L_fail_smmu

    adrp    x0, str_all_ok
    add     x0, x0, :lo12:str_all_ok
    bl      uart_puts
    b       power_off

.L_fail_parity:
    adrp    x0, str_fail_parity
    add     x0, x0, :lo12:str_fail_parity
    bl      uart_puts
    b       power_off

.L_fail_mte:
    adrp    x0, str_fail_mte
    add     x0, x0, :lo12:str_fail_mte
    bl      uart_puts
    b       power_off

.L_fail_ramfb:
    adrp    x0, str_fail_ramfb
    add     x0, x0, :lo12:str_fail_ramfb
    bl      uart_puts
    b       power_off

.L_fail_pcie:
    adrp    x0, str_fail_pcie
    add     x0, x0, :lo12:str_fail_pcie
    bl      uart_puts
    b       power_off

.L_fail_smmu:
    adrp    x0, str_fail_smmu
    add     x0, x0, :lo12:str_fail_smmu
    bl      uart_puts
    b       power_off

.L_park:
    wfi
    b       .L_park

power_off:
    adrp    x1, g_boot_el
    add     x1, x1, :lo12:g_boot_el
    ldr     w1, [x1]
    ldr     x0, =PSCI_SYSTEM_OFF
    cmp     w1, #2
    b.eq    .L_psci_smc
    hvc     #0
    b       .L_park
.L_psci_smc:
    smc     #0
    hvc     #0
    b       .L_park

.section .text, "ax"

.balign 2048
vectors_el2:
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2
.balign 128
    b       .L_unexpected_el2

.L_unexpected_el2:
    adrp    x0, str_exc_el2
    add     x0, x0, :lo12:str_exc_el2
    bl      uart_puts
    mrs     x0, esr_el2
    bl      uart_put_hex64
    mov     w0, #' '
    bl      uart_putc
    mrs     x0, elr_el2
    bl      uart_put_hex64
    mov     w0, #' '
    bl      uart_putc
    mrs     x0, far_el2
    bl      uart_put_hex64
    adrp    x0, str_nl
    add     x0, x0, :lo12:str_nl
    bl      uart_puts
    ldr     x0, =PSCI_SYSTEM_OFF
    smc     #0
    hvc     #0
    b       .L_park

.balign 2048
vectors_el1:
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_sync_el1h
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc
.balign 128
    b       .L_unexpected_exc

.L_sync_el1h:
    sub     sp, sp, #48
    stp     x0, x1, [sp, #0]
    stp     x2, x3, [sp, #16]
    stp     x4, x5, [sp, #32]

    mrs     x0, esr_el1
    lsr     x1, x0, #26
    and     x1, x1, #0x3f
    cmp     x1, #0x25
    b.ne    .L_unexpected_exc_restore

    and     x2, x0, #0x3f
    cmp     x2, #0x11
    b.ne    .L_unexpected_exc_restore

    adrp    x3, g_mte_expected_far
    add     x3, x3, :lo12:g_mte_expected_far
    ldr     x4, [x3]
    mrs     x5, far_el1
    cmp     x5, x4
    b.ne    .L_unexpected_exc_restore

    adrp    x3, g_mte_expected_elr
    add     x3, x3, :lo12:g_mte_expected_elr
    ldr     x4, [x3]
    mrs     x5, elr_el1
    cmp     x5, x4
    b.ne    .L_unexpected_exc_restore

    adrp    x3, g_mte_fault_seen
    add     x3, x3, :lo12:g_mte_fault_seen
    mov     w4, #1
    str     w4, [x3]

    add     x5, x5, #4
    msr     elr_el1, x5

    ldp     x4, x5, [sp, #32]
    ldp     x2, x3, [sp, #16]
    ldp     x0, x1, [sp, #0]
    add     sp, sp, #48
    eret

.L_unexpected_exc_restore:
    ldp     x4, x5, [sp, #32]
    ldp     x2, x3, [sp, #16]
    ldp     x0, x1, [sp, #0]
    add     sp, sp, #48
.L_unexpected_exc:
    adrp    x0, str_exc
    add     x0, x0, :lo12:str_exc
    bl      uart_puts
    mrs     x0, esr_el1
    bl      uart_put_hex64
    mov     w0, #' '
    bl      uart_putc
    mrs     x0, elr_el1
    bl      uart_put_hex64
    mov     w0, #' '
    bl      uart_putc
    mrs     x0, far_el1
    bl      uart_put_hex64
    adrp    x0, str_nl
    add     x0, x0, :lo12:str_nl
    bl      uart_puts
    b       power_off

uart_putc:
    ldr     x2, =PL011_BASE
.L_uart_wait:
    ldr     w3, [x2, #PL011_FR]
    tbnz    w3, #5, .L_uart_wait
    str     w0, [x2, #PL011_DR]
    ret

uart_puts:
    stp     x19, x30, [sp, #-16]!
    mov     x19, x0
.L_puts_loop:
    ldrb    w0, [x19], #1
    cbz     w0, .L_puts_done
    bl      uart_putc
    b       .L_puts_loop
.L_puts_done:
    ldp     x19, x30, [sp], #16
    ret

uart_put_hex64:
    stp     x19, x30, [sp, #-32]!
    str     x20, [sp, #16]
    mov     x19, x0
    mov     x20, #60
.L_hex_loop:
    lsr     x0, x19, x20
    and     x0, x0, #0xf
    cmp     x0, #10
    b.lo    .L_hex_digit
    add     x0, x0, #('a' - 10)
    b       .L_hex_emit
.L_hex_digit:
    add     x0, x0, #'0'
.L_hex_emit:
    bl      uart_putc
    cbz     x20, .L_hex_done
    sub     x20, x20, #4
    b       .L_hex_loop
.L_hex_done:
    ldr     x20, [sp, #16]
    ldp     x19, x30, [sp], #32
    ret

dcache_clean_range:
    mrs     x2, ctr_el0
    ubfx    x2, x2, #16, #4
    mov     x3, #4
    lsl     x3, x3, x2
    sub     x4, x3, #1
    add     x5, x0, x1
    bic     x0, x0, x4
.L_dc_clean_loop:
    cmp     x0, x5
    b.hs    .L_dc_clean_done
    dc      cvac, x0
    add     x0, x0, x3
    b       .L_dc_clean_loop
.L_dc_clean_done:
    dsb     sy
    ret

dcache_civac_range:
    mrs     x2, ctr_el0
    ubfx    x2, x2, #16, #4
    mov     x3, #4
    lsl     x3, x3, x2
    sub     x4, x3, #1
    add     x5, x0, x1
    bic     x0, x0, x4
.L_dc_civac_loop:
    cmp     x0, x5
    b.hs    .L_dc_civac_done
    dc      civac, x0
    add     x0, x0, x3
    b       .L_dc_civac_loop
.L_dc_civac_done:
    dsb     sy
    ret

check_armv92_parity:
    stp     x29, x30, [sp, #-32]!
    str     x19, [sp, #16]

    mrs     x0, id_aa64isar0_el1
    ubfx    x1, x0, #20, #4
    cmp     x1, #2
    b.lo    .L_parity_fail
    ubfx    x1, x0, #56, #4
    cmp     x1, #2
    b.lo    .L_parity_fail

    mrs     x0, id_aa64pfr1_el1
    ubfx    x1, x0, #0, #4
    cmp     x1, #1
    b.lo    .L_parity_fail
    ubfx    x1, x0, #8, #4
    cmp     x1, #2
    b.lo    .L_parity_fail

    mrs     x0, id_aa64pfr0_el1
    ubfx    x1, x0, #32, #4
    cmp     x1, #1
    b.lo    .L_parity_fail

    mrs     x0, id_aa64isar2_el1
    ubfx    x19, x0, #28, #4
    ubfx    x2, x0, #12, #4
    ubfx    x4, x0, #8, #4

    mrs     x0, id_aa64isar1_el1
    ubfx    x3, x0, #4, #4
    orr     x2, x2, x3
    ubfx    x3, x0, #8, #4
    orr     x2, x2, x3
    cbz     x2, .L_parity_fail

    ubfx    x3, x0, #24, #4
    orr     x4, x4, x3
    ubfx    x3, x0, #28, #4
    orr     x4, x4, x3
    cbz     x4, .L_parity_fail

    .inst   0xd50322df
    dsb     ish
    isb

    adrp    x0, str_clrbhb
    add     x0, x0, :lo12:str_clrbhb
    bl      uart_puts
    cmp     x19, #10
    b.lo    .L_clrbhb_dig
    add     w0, w19, #('a' - 10)
    b       .L_clrbhb_emit
.L_clrbhb_dig:
    add     w0, w19, #'0'
.L_clrbhb_emit:
    bl      uart_putc
    adrp    x0, str_nl
    add     x0, x0, :lo12:str_nl
    bl      uart_puts

    cbnz    x19, .L_clrbhb_ok
    adrp    x0, str_clrbhb_waiver
    add     x0, x0, :lo12:str_clrbhb_waiver
    bl      uart_puts
.L_clrbhb_ok:
    adrp    x0, str_armv92_ok
    add     x0, x0, :lo12:str_armv92_ok
    bl      uart_puts
    mov     x0, #0
    ldr     x19, [sp, #16]
    ldp     x29, x30, [sp], #32
    ret

.L_parity_fail:
    mov     x0, #1
    ldr     x19, [sp, #16]
    ldp     x29, x30, [sp], #32
    ret

check_mte_fault:
    stp     x29, x30, [sp, #-48]!
    stp     x19, x20, [sp, #16]
    str     x21, [sp, #32]

    adrp    x0, __pt_l0
    add     x0, x0, :lo12:__pt_l0
    adrp    x1, __pt_l1_low
    add     x1, x1, :lo12:__pt_l1_low
    adrp    x2, __pt_l2_ram
    add     x2, x2, :lo12:__pt_l2_ram
    adrp    x14, __pt_l3_img
    add     x14, x14, :lo12:__pt_l3_img

    orr     x3, x1, #3
    str     x3, [x0, #0]

    ldr     x4, =0x0060000000000401
    str     x4, [x1, #0]

    orr     x3, x2, #3
    str     x3, [x1, #8]

    ldr     x5, =0x0000004000000000
    orr     x5, x5, x4
    str     x5, [x1, #(256 * 8)]

    adrp    x15, __text_start
    add     x15, x15, :lo12:__text_start
    adrp    x16, __text_end
    add     x16, x16, :lo12:__text_end
    adrp    x17, __rodata_start
    add     x17, x17, :lo12:__rodata_start
    adrp    x18, __rodata_end
    add     x18, x18, :lo12:__rodata_end

    mov     x9, #0
    mov     x10, #0x40000000
    ldr     x11, =0x0040000000000787
    ldr     x12, =0x0060000000000787
    ldr     x13, =0x0060000000000707
.L_fill_l3:
    cmp     x9, #512
    b.hs    .L_fill_l3_done
    cmp     x10, x15
    b.lo    .L_l3_chk_ro
    cmp     x10, x16
    b.hs    .L_l3_chk_ro
    orr     x6, x10, x11
    b       .L_l3_store
.L_l3_chk_ro:
    cmp     x10, x17
    b.lo    .L_l3_rw
    cmp     x10, x18
    b.hs    .L_l3_rw
    orr     x6, x10, x12
    b       .L_l3_store
.L_l3_rw:
    orr     x6, x10, x13
.L_l3_store:
    str     x6, [x14, x9, lsl #3]
    add     x10, x10, #0x1000
    add     x9, x9, #1
    b       .L_fill_l3
.L_fill_l3_done:

    orr     x3, x14, #3
    str     x3, [x2, #0]

    adrp    x6, __mte_block_start
    add     x6, x6, :lo12:__mte_block_start
    ldr     x7, =0x40000000
    sub     x8, x6, x7
    lsr     x8, x8, #21

    mov     x9, #1
    ldr     x10, =0x40200000
    ldr     x11, =0x0060000000000705
    ldr     x12, =0x0060000000000709
.L_fill_l2:
    cmp     x9, #512
    b.hs    .L_fill_l2_done
    cmp     x9, x8
    csel    x13, x12, x11, eq
    orr     x13, x10, x13
    str     x13, [x2, x9, lsl #3]
    add     x10, x10, #0x200000
    add     x9, x9, #1
    b       .L_fill_l2
.L_fill_l2_done:

    ldr     x3, =0x0000000000f0ff00
    msr     mair_el1, x3

    ldr     x3, =0x0000002200803518
    msr     tcr_el1, x3

    msr     ttbr0_el1, x0
    msr     ttbr1_el1, xzr

    mov     x3, #0xfffe
    msr     gcr_el1, x3
    msr     rgsr_el1, xzr

    tlbi    vmalle1
    ic      iallu
    dsb     sy
    isb

    mrs     x3, sctlr_el1
    ldr     x4, =0x00000c0000081005
    orr     x3, x3, x4
    bic     x3, x3, #(1 << 41)
    orr     x3, x3, #(1 << 40)
    msr     sctlr_el1, x3
    isb

    mrs     x3, sctlr_el1
    tbz     x3, #19, .L_mte_fail

    adrp    x0, str_wx_ok
    add     x0, x0, :lo12:str_wx_ok
    bl      uart_puts

    adrp    x19, __mte_block_start
    add     x19, x19, :lo12:__mte_block_start
    mov     x3, #(0xff << 56)
    bic     x19, x19, x3
    lsr     x4, x19, #12
    tlbi    rvae1is, x4
    dsb     ish
    isb

    orr     x20, x19, #(1 << 56)
    orr     x21, x19, #(2 << 56)

    stg     x20, [x20]
    ldr     x4, =0x123456789abcdef0
    str     x4, [x20]
    ldg     x5, [x20]
    ubfx    x5, x5, #56, #4
    cmp     x5, #1
    b.ne    .L_mte_fail
    ldr     x6, [x20]
    cmp     x6, x4
    b.ne    .L_mte_fail

    adrp    x7, g_mte_fault_seen
    add     x7, x7, :lo12:g_mte_fault_seen
    str     wzr, [x7]

    adrp    x3, g_mte_expected_far
    add     x3, x3, :lo12:g_mte_expected_far
    str     x21, [x3]

    adrp    x3, g_mte_expected_elr
    add     x3, x3, :lo12:g_mte_expected_elr
    adr     x4, .L_mte_fault_insn
    str     x4, [x3]
    dsb     sy

.L_mte_fault_insn:
    ldr     x8, [x21]

    ldr     w9, [x7]
    cmp     w9, #1
    b.ne    .L_mte_fail

    adrp    x0, str_mte_ok
    add     x0, x0, :lo12:str_mte_ok
    bl      uart_puts
    mov     x0, #0
    ldr     x21, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

.L_mte_fail:
    mov     x0, #1
    ldr     x21, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

fwcfg_dma_xfer:
    stp     x29, x30, [sp, #-48]!
    stp     x19, x20, [sp, #16]
    str     x21, [sp, #32]

    adrp    x19, g_fwcfg_dma
    add     x19, x19, :lo12:g_fwcfg_dma

    rev     w0, w0
    str     w0, [x19, #0]
    rev     w1, w1
    str     w1, [x19, #4]
    rev     x2, x2
    str     x2, [x19, #8]

    mov     x0, x19
    mov     x1, #16
    bl      dcache_civac_range

    mov     x20, x19
    lsr     x21, x20, #32
    rev     w21, w21
    rev     w20, w20

    ldr     x6, =FW_CFG_BASE
    str     w21, [x6, #FW_CFG_DMA]
    str     w20, [x6, #(FW_CFG_DMA + 4)]
    dsb     sy

    mov     w20, #0x10000
.L_dma_poll:
    mov     x0, x19
    mov     x1, #16
    bl      dcache_civac_range
    ldr     w8, [x19, #0]
    cbz     w8, .L_dma_done
    tbnz    w8, #0, .L_dma_err
    subs    w20, w20, #1
    b.ne    .L_dma_poll
.L_dma_err:
    mov     x0, #1
    b       .L_dma_ret
.L_dma_done:
    mov     x0, #0
.L_dma_ret:
    ldr     x21, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

check_ramfb_fwcfg:
    stp     x29, x30, [sp, #-48]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]

    adrp    x22, g_fwcfg_buf
    add     x22, x22, :lo12:g_fwcfg_buf
    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range

    mov     w0, #((FW_CFG_SIGNATURE << 16) | FW_CFG_DMA_SEL | FW_CFG_DMA_READ)
    mov     w1, #4
    mov     x2, x22
    bl      fwcfg_dma_xfer
    cbnz    x0, .L_ramfb_fail

    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range
    ldr     w3, [x22]
    ldr     w4, =0x554d4551
    cmp     w3, w4
    b.ne    .L_ramfb_fail

    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range
    ldr     w0, =((FW_CFG_FILE_DIR << 16) | FW_CFG_DMA_SEL | FW_CFG_DMA_READ)
    mov     w1, #4
    mov     x2, x22
    bl      fwcfg_dma_xfer
    cbnz    x0, .L_ramfb_fail

    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range
    ldr     w19, [x22]
    rev     w19, w19
    cmp     w19, #FW_CFG_MAX_FILES
    b.hi    .L_ramfb_fail
    mov     w20, #0
    mov     w21, #0

.L_dir_loop:
    cbz     w19, .L_dir_done
    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range
    mov     w0, #FW_CFG_DMA_READ
    mov     w1, #64
    mov     x2, x22
    bl      fwcfg_dma_xfer
    cbnz    x0, .L_ramfb_fail

    mov     x0, x22
    mov     x1, #64
    bl      dcache_civac_range
    add     x0, x22, #8
    adrp    x1, str_etc_ramfb
    add     x1, x1, :lo12:str_etc_ramfb
    mov     x2, #56
    bl      streq_n
    cbnz    x0, .L_found_ramfb

    sub     w19, w19, #1
    b       .L_dir_loop

.L_found_ramfb:
    ldrh    w20, [x22, #4]
    rev16   w20, w20
    and     w20, w20, #0xffff
    mov     w21, #1

.L_dir_done:
    cbz     w21, .L_ramfb_fail

    ldr     x3, =FB_BASE
    rev     x3, x3
    str     x3, [x22, #0]
    ldr     w3, =FB_XRGB8888
    rev     w3, w3
    str     w3, [x22, #8]
    str     wzr, [x22, #12]
    mov     w3, #FB_WIDTH
    rev     w3, w3
    str     w3, [x22, #16]
    mov     w3, #FB_HEIGHT
    rev     w3, w3
    str     w3, [x22, #20]
    mov     w3, #FB_STRIDE
    rev     w3, w3
    str     w3, [x22, #24]
    mov     x0, x22
    mov     x1, #28
    bl      dcache_clean_range

    lsl     w0, w20, #16
    orr     w0, w0, #(FW_CFG_DMA_SEL | FW_CFG_DMA_WRITE)
    mov     w1, #28
    mov     x2, x22
    bl      fwcfg_dma_xfer
    cbnz    x0, .L_ramfb_fail

    ldr     x3, =FB_BASE
    ldr     x4, =0x002474e0002474e0
    ldr     x5, =FB_BYTES
    add     x5, x3, x5
.L_fb_paint:
    cmp     x3, x5
    b.hs    .L_fb_paint_done
    stp     x4, x4, [x3], #16
    b       .L_fb_paint
.L_fb_paint_done:
    ldr     x0, =FB_BASE
    ldr     x1, =FB_BYTES
    bl      dcache_clean_range

    adrp    x0, str_ramfb_ok
    add     x0, x0, :lo12:str_ramfb_ok
    bl      uart_puts
    mov     x0, #0
    ldp     x21, x22, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

.L_ramfb_fail:
    mov     x0, #1
    ldp     x21, x22, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

streq_n:
    cbz     x2, .L_streq_no
    ldrb    w3, [x0], #1
    ldrb    w4, [x1], #1
    cmp     w3, w4
    b.ne    .L_streq_no
    cbz     w3, .L_streq_yes
    sub     x2, x2, #1
    b       streq_n
.L_streq_no:
    mov     x0, #0
    ret
.L_streq_yes:
    mov     x0, #1
    ret

virtio_find_caps:
    stp     x29, x30, [sp, #-48]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]

    mov     x19, x0
    mov     x20, x1
    mov     x21, x2
    adrp    x22, g_bar_sizes
    add     x22, x22, :lo12:g_bar_sizes

    str     xzr, [x21, #0]
    str     xzr, [x21, #8]
    str     wzr, [x21, #16]
    str     wzr, [x21, #20]

    ldrb    w10, [x19, #0x34]
    and     w10, w10, #0xfc
    mov     w11, #48
.L_vcap_loop:
    cbz     w11, .L_vcap_done
    cbz     w10, .L_vcap_done
    cmp     w10, #0x40
    b.lo    .L_vcap_err
    cmp     w10, #0xfc
    b.hi    .L_vcap_err

    ldrb    w12, [x19, x10]
    add     w13, w10, #1
    ldrb    w14, [x19, x13]
    cmp     w12, #0x09
    b.ne    .L_vcap_next

    cmp     w10, #0xf0
    b.hi    .L_vcap_err
    add     w13, w10, #2
    ldrb    w15, [x19, x13]
    cmp     w15, #16
    b.lo    .L_vcap_next

    add     w13, w10, #3
    ldrb    w15, [x19, x13]
    cmp     w15, #VIRTIO_CAP_COMMON
    b.eq    .L_vcap_match
    cmp     w15, #VIRTIO_CAP_NOTIFY
    b.ne    .L_vcap_next

.L_vcap_match:
    add     w13, w10, #4
    ldrb    w16, [x19, x13]
    cmp     w16, #6
    b.hs    .L_vcap_err

    ldr     x17, [x20, x16, lsl #3]
    cbz     x17, .L_vcap_err
    ldr     x18, [x22, x16, lsl #3]
    cbz     x18, .L_vcap_err

    add     w13, w10, #8
    ldr     w6, [x19, x13]
    add     w13, w10, #12
    ldr     w7, [x19, x13]

    cmp     w15, #VIRTIO_CAP_COMMON
    b.ne    .L_vcap_chk_notify
    cmp     w7, #VIRTIO_COMMON_MIN
    b.lo    .L_vcap_err
    cmp     x18, #VIRTIO_COMMON_MIN
    b.lo    .L_vcap_err
    sub     x8, x18, #VIRTIO_COMMON_MIN
    cmp     x6, x8
    b.hi    .L_vcap_err
    add     x8, x17, x6
    str     x8, [x21, #0]
    b       .L_vcap_next

.L_vcap_chk_notify:
    add     w13, w10, #2
    ldrb    w8, [x19, x13]
    cmp     w8, #20
    b.lo    .L_vcap_err
    cmp     w10, #0xec
    b.hi    .L_vcap_err
    cmp     w7, #VIRTIO_NOTIFY_MIN
    b.lo    .L_vcap_err
    cmp     x18, #VIRTIO_NOTIFY_MIN
    b.lo    .L_vcap_err
    sub     x8, x18, #VIRTIO_NOTIFY_MIN
    cmp     x6, x8
    b.hi    .L_vcap_err
    add     x8, x17, x6
    str     x8, [x21, #8]
    str     w7, [x21, #16]
    add     w13, w10, #16
    ldr     w8, [x19, x13]
    str     w8, [x21, #20]

.L_vcap_next:
    and     w10, w14, #0xfc
    sub     w11, w11, #1
    b       .L_vcap_loop

.L_vcap_done:
    mov     x0, #0
    b       .L_vcap_ret
.L_vcap_err:
    mov     x0, #1
.L_vcap_ret:
    ldp     x21, x22, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #48
    ret

virtio_probe_common:
    strb    wzr, [x0, #0x14]
    dsb     sy
    ldrb    w2, [x0, #0x14]
    cbnz    w2, .L_vp_err

    mov     w2, #3
    strb    w2, [x0, #0x14]
    dsb     sy
    ldrb    w2, [x0, #0x14]
    and     w2, w2, #3
    cmp     w2, #3
    b.ne    .L_vp_err

    mov     w2, #1
    str     w2, [x0, #0x00]
    dsb     sy
    ldr     w2, [x0, #0x04]
    tbz     w2, #0, .L_vp_err

    ldrh    w2, [x0, #0x12]
    cmp     w2, w1
    b.lo    .L_vp_err

    strb    wzr, [x0, #0x14]
    dsb     sy
    mov     x0, #0
    ret
.L_vp_err:
    strb    wzr, [x0, #0x14]
    dsb     sy
    mov     x0, #1
    ret

check_pcie_devices:
    stp     x29, x30, [sp, #-96]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]
    stp     x23, x24, [sp, #48]
    stp     x25, x26, [sp, #64]
    stp     x27, x28, [sp, #80]

    ldr     x19, =ECAM_BASE
    ldr     x20, =BAR_START
    ldr     x21, =BAR_LIMIT
    mov     x22, #0
    mov     w26, #0

.L_pci_slot_loop:
    cmp     x22, #32
    b.hs    .L_pci_done

    lsl     x23, x22, #15
    add     x23, x19, x23
    ldr     w24, [x23, #0]
    cmn     w24, #1
    b.eq    .L_pci_next_slot

    ldrb    w27, [x23, #0x0e]
    mov     x28, #1
    tbz     w27, #7, .L_pci_func_init
    mov     x28, #8

.L_pci_func_init:
    mov     x27, #0
.L_pci_func_loop:
    cmp     x27, x28
    b.hs    .L_pci_next_slot

    lsl     x23, x22, #15
    orr     x23, x23, x27, lsl #12
    add     x23, x19, x23
    ldr     w24, [x23, #0]
    cmn     w24, #1
    b.eq    .L_pci_next_func

    ldrb    w9, [x23, #0x0e]
    and     w9, w9, #0x7f
    cbnz    w9, .L_pci_next_func

    adrp    x25, g_bar_bases
    add     x25, x25, :lo12:g_bar_bases
    adrp    x8, g_bar_sizes
    add     x8, x8, :lo12:g_bar_sizes
    mov     x9, #0
.L_clear_bars:
    cmp     x9, #6
    b.hs    .L_clear_done
    str     xzr, [x25, x9, lsl #3]
    str     xzr, [x8, x9, lsl #3]
    add     x9, x9, #1
    b       .L_clear_bars
.L_clear_done:

    mov     x9, #0
.L_bar_loop:
    cmp     x9, #6
    b.hs    .L_bar_done
    lsl     x10, x9, #2
    add     x10, x10, #0x10

    ldr     w11, [x23, x10]
    mov     w12, #0xffffffff
    str     w12, [x23, x10]
    dsb     sy
    ldr     w13, [x23, x10]
    str     w11, [x23, x10]
    dsb     sy

    cbz     w13, .L_bar_adv1
    cmn     w13, #1
    b.eq    .L_bar_adv1
    tbnz    w11, #0, .L_bar_adv1

    and     w14, w13, #0xfffffff0
    cbz     w14, .L_bar_adv1
    mvn     w15, w14
    add     w15, w15, #1
    and     x15, x15, #0xffffffff

    and     w18, w11, #6
    cmp     w18, #4
    b.ne    .L_bar_place
    cmp     x9, #5
    b.hs    .L_pci_fail
    add     x14, x10, #4
    ldr     w12, [x23, x14]
    mov     w16, #0xffffffff
    str     w16, [x23, x14]
    dsb     sy
    ldr     w17, [x23, x14]
    str     w12, [x23, x14]
    dsb     sy
    cmn     w17, #1
    b.ne    .L_pci_fail

.L_bar_place:
    sub     x16, x15, #1
    add     x20, x20, x16
    bic     x20, x20, x16
    cmp     x20, x21
    b.hi    .L_pci_fail
    sub     x17, x21, x20
    cmp     x15, x17
    b.hi    .L_pci_fail

    str     w20, [x23, x10]
    str     x20, [x25, x9, lsl #3]
    adrp    x8, g_bar_sizes
    add     x8, x8, :lo12:g_bar_sizes
    str     x15, [x8, x9, lsl #3]
    add     x20, x20, x15

    cmp     w18, #4
    b.ne    .L_bar_adv1
    add     x10, x10, #4
    str     wzr, [x23, x10]
    add     x9, x9, #2
    b       .L_bar_loop

.L_bar_adv1:
    add     x9, x9, #1
    b       .L_bar_loop

.L_bar_done:
    mov     w10, #0x0006
    strh    w10, [x23, #0x04]
    dsb     sy

    ldr     w10, =0x00131b36
    cmp     w24, w10
    b.eq    .L_init_ufs

    ldr     w10, =0x00071b36
    cmp     w24, w10
    b.eq    .L_init_sdhci

    ldr     w10, =0x000d1b36
    cmp     w24, w10
    b.eq    .L_init_xhci

    ldr     w10, =0x10521af4
    cmp     w24, w10
    b.eq    .L_init_tablet

    ldr     w10, =0x10411af4
    cmp     w24, w10
    b.eq    .L_init_net

    b       .L_pci_next_func

.L_init_ufs:
    ldr     x11, [x25, #0]
    cbz     x11, .L_pci_fail
    ldr     w12, [x11, #0x00]
    cbz     w12, .L_pci_fail
    and     w12, w12, #0x1f
    cbz     w12, .L_pci_fail
    ldr     w13, [x11, #0x08]
    cbz     w13, .L_pci_fail
    mov     w12, #1
    str     w12, [x11, #0x34]
    dsb     sy
    mov     w14, #0x10000
.L_ufs_poll:
    ldr     w12, [x11, #0x34]
    tbnz    w12, #0, .L_ufs_hcs
    subs    w14, w14, #1
    b.ne    .L_ufs_poll
    b       .L_pci_fail
.L_ufs_hcs:
    ldr     w12, [x11, #0x30]
    tbz     w12, #3, .L_pci_fail
    orr     w26, w26, #1
    adrp    x0, str_ufs_ok
    add     x0, x0, :lo12:str_ufs_ok
    bl      uart_puts
    b       .L_pci_next_func

.L_init_sdhci:
    ldr     x11, [x25, #0]
    cbz     x11, .L_pci_fail
    ldr     w12, [x11, #0x40]
    cbz     w12, .L_pci_fail
    ldrh    w13, [x11, #0xfe]
    and     w13, w13, #0xff
    cmp     w13, #4
    b.hi    .L_pci_fail
    mov     w12, #1
    strb    w12, [x11, #0x2f]
    dsb     sy
    mov     w14, #0x10000
.L_sdhci_poll:
    ldrb    w12, [x11, #0x2f]
    tbz     w12, #0, .L_sdhci_ok
    subs    w14, w14, #1
    b.ne    .L_sdhci_poll
    b       .L_pci_fail
.L_sdhci_ok:
    orr     w26, w26, #2
    adrp    x0, str_sdhci_ok
    add     x0, x0, :lo12:str_sdhci_ok
    bl      uart_puts
    b       .L_pci_next_func

.L_init_xhci:
    ldr     x11, [x25, #0]
    cbz     x11, .L_pci_fail
    ldr     w12, [x11, #0x00]
    lsr     w13, w12, #16
    cbz     w13, .L_pci_fail
    ldr     w14, [x11, #0x04]
    and     w15, w14, #0xff
    cbz     w15, .L_pci_fail
    lsr     w16, w14, #24
    cbz     w16, .L_pci_fail
    orr     w26, w26, #4
    adrp    x0, str_xhci_ok
    add     x0, x0, :lo12:str_xhci_ok
    bl      uart_puts
    b       .L_pci_next_func

.L_init_tablet:
    mov     x0, x23
    mov     x1, x25
    adrp    x2, g_vcap_info
    add     x2, x2, :lo12:g_vcap_info
    bl      virtio_find_caps
    cbnz    x0, .L_pci_fail
    adrp    x2, g_vcap_info
    add     x2, x2, :lo12:g_vcap_info
    ldr     x0, [x2, #0]
    cbz     x0, .L_pci_fail
    mov     w1, #1
    bl      virtio_probe_common
    cbnz    x0, .L_pci_fail
    orr     w26, w26, #8
    adrp    x0, str_tablet_ok
    add     x0, x0, :lo12:str_tablet_ok
    bl      uart_puts
    b       .L_pci_next_func

.L_init_net:
    mov     x0, x23
    mov     x1, x25
    adrp    x2, g_vcap_info
    add     x2, x2, :lo12:g_vcap_info
    bl      virtio_find_caps
    cbnz    x0, .L_pci_fail
    adrp    x2, g_vcap_info
    add     x2, x2, :lo12:g_vcap_info
    ldr     x0, [x2, #0]
    cbz     x0, .L_pci_fail
    ldr     x3, [x2, #8]
    cbz     x3, .L_pci_fail
    mov     w1, #2
    bl      virtio_probe_common
    cbnz    x0, .L_pci_fail

    adrp    x2, g_vcap_info
    add     x2, x2, :lo12:g_vcap_info
    adrp    x3, g_net_common_cfg
    add     x3, x3, :lo12:g_net_common_cfg
    ldr     x4, [x2, #0]
    str     x4, [x3]
    adrp    x3, g_net_notify_base
    add     x3, x3, :lo12:g_net_notify_base
    ldr     x4, [x2, #8]
    str     x4, [x3]
    adrp    x3, g_net_notify_len
    add     x3, x3, :lo12:g_net_notify_len
    ldr     w4, [x2, #16]
    str     w4, [x3]
    adrp    x3, g_net_notify_mul
    add     x3, x3, :lo12:g_net_notify_mul
    ldr     w4, [x2, #20]
    str     w4, [x3]
    lsl     x4, x22, #3
    orr     x4, x4, x27
    adrp    x3, g_net_sid
    add     x3, x3, :lo12:g_net_sid
    str     w4, [x3]

    orr     w26, w26, #16
    adrp    x0, str_net_ok
    add     x0, x0, :lo12:str_net_ok
    bl      uart_puts
    b       .L_pci_next_func

.L_pci_next_func:
    add     x27, x27, #1
    b       .L_pci_func_loop

.L_pci_next_slot:
    add     x22, x22, #1
    b       .L_pci_slot_loop

.L_pci_done:
    cmp     w26, #31
    b.ne    .L_pci_fail
    mov     x0, #0
    b       .L_pci_ret

.L_pci_fail:
    mov     x0, #1
.L_pci_ret:
    ldp     x27, x28, [sp, #80]
    ldp     x25, x26, [sp, #64]
    ldp     x23, x24, [sp, #48]
    ldp     x21, x22, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #96
    ret

check_smmuv3:
    stp     x29, x30, [sp, #-80]!
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]
    stp     x23, x24, [sp, #48]
    stp     x25, x26, [sp, #64]

    ldr     x19, =SMMUV3_BASE
    ldr     w2, [x19, #SMMUV3_IDR0]
    cbz     w2, .L_smmu_fail
    ldr     w3, [x19, #SMMUV3_IDR1]
    cbz     w3, .L_smmu_fail

    ldr     w4, [x19, #SMMUV3_CR0]
    tbnz    w4, #0, .L_smmu_fail
    ldr     w4, [x19, #SMMUV3_CR0ACK]
    tbnz    w4, #0, .L_smmu_fail

    ldr     w4, [x19, #SMMUV3_GBPA]
    orr     w4, w4, #(1 << 20)
    orr     w4, w4, #(1 << 31)
    str     w4, [x19, #SMMUV3_GBPA]
    dsb     sy
    mov     w5, #0x10000
.L_smmu_gbpa_poll:
    ldr     w4, [x19, #SMMUV3_GBPA]
    tbz     w4, #31, .L_smmu_gbpa_done
    subs    w5, w5, #1
    b.ne    .L_smmu_gbpa_poll
    b       .L_smmu_fail
.L_smmu_gbpa_done:
    tbz     w4, #20, .L_smmu_fail

    adrp    x0, g_smmu_strtab
    add     x0, x0, :lo12:g_smmu_strtab
    mov     x1, #16384
    bl      dcache_clean_range
    adrp    x0, g_smmu_cmdq
    add     x0, x0, :lo12:g_smmu_cmdq
    mov     x1, #4096
    bl      dcache_clean_range
    adrp    x0, g_smmu_eventq
    add     x0, x0, :lo12:g_smmu_eventq
    mov     x1, #4096
    bl      dcache_civac_range

    adrp    x2, g_smmu_strtab
    add     x2, x2, :lo12:g_smmu_strtab
    mov     x3, #(1 << 62)
    orr     x3, x2, x3
    str     x3, [x19, #SMMUV3_STR_BASE]
    mov     w3, #8
    str     w3, [x19, #SMMUV3_STR_CFG]

    adrp    x2, g_smmu_cmdq
    add     x2, x2, :lo12:g_smmu_cmdq
    mov     x3, #(1 << 62)
    orr     x3, x2, x3
    orr     x3, x3, #6
    str     x3, [x19, #SMMUV3_CMDQ_BASE]
    str     wzr, [x19, #SMMUV3_CMDQ_PROD]
    str     wzr, [x19, #SMMUV3_CMDQ_CONS]

    adrp    x2, g_smmu_eventq
    add     x2, x2, :lo12:g_smmu_eventq
    mov     x3, #(1 << 62)
    orr     x3, x2, x3
    orr     x3, x3, #6
    str     x3, [x19, #SMMUV3_EVTQ_BASE]
    str     wzr, [x19, #SMMUV3_EVTQ_PROD]
    str     wzr, [x19, #SMMUV3_EVTQ_CONS]
    dsb     sy

    mov     w3, #0x0d
    str     w3, [x19, #SMMUV3_CR0]
    dsb     sy
    mov     w5, #0x10000
    mov     w6, #0x0d
.L_smmu_cr0_poll:
    ldr     w4, [x19, #SMMUV3_CR0ACK]
    and     w4, w4, w6
    cmp     w4, w6
    b.eq    .L_smmu_enabled
    subs    w5, w5, #1
    b.ne    .L_smmu_cr0_poll
    b       .L_smmu_fail

.L_smmu_enabled:
    adrp    x2, g_smmu_cmdq
    add     x2, x2, :lo12:g_smmu_cmdq
    mov     x3, #0x04
    str     x3, [x2, #0]
    str     xzr, [x2, #8]
    mov     x3, #0x46
    str     x3, [x2, #16]
    str     xzr, [x2, #24]
    mov     x0, x2
    mov     x1, #32
    bl      dcache_clean_range

    mov     w3, #2
    str     w3, [x19, #SMMUV3_CMDQ_PROD]
    dsb     sy
    mov     w5, #0x10000
.L_smmu_cmd_poll:
    ldr     w4, [x19, #SMMUV3_CMDQ_CONS]
    and     w4, w4, #0x7f
    cmp     w4, #2
    b.eq    .L_smmu_cmd_ok
    subs    w5, w5, #1
    b.ne    .L_smmu_cmd_poll
    b       .L_smmu_fail

.L_smmu_cmd_ok:
    ldr     w4, [x19, #SMMUV3_GERROR]
    ldr     w5, [x19, #SMMUV3_GERRORN]
    cmp     w4, w5
    b.ne    .L_smmu_fail

    adrp    x2, g_net_common_cfg
    add     x2, x2, :lo12:g_net_common_cfg
    ldr     x20, [x2]
    cbz     x20, .L_smmu_fail
    adrp    x2, g_net_notify_base
    add     x2, x2, :lo12:g_net_notify_base
    ldr     x26, [x2]
    cbz     x26, .L_smmu_fail
    adrp    x2, g_net_notify_len
    add     x2, x2, :lo12:g_net_notify_len
    ldr     w14, [x2]
    adrp    x2, g_net_notify_mul
    add     x2, x2, :lo12:g_net_notify_mul
    ldr     w15, [x2]
    adrp    x2, g_net_sid
    add     x2, x2, :lo12:g_net_sid
    ldr     w25, [x2]

    strb    wzr, [x20, #0x14]
    dsb     sy
    mov     w12, #3
    strb    w12, [x20, #0x14]
    dsb     sy
    mov     w12, #1
    str     w12, [x20, #0x00]
    dsb     sy
    mov     w12, #1
    str     w12, [x20, #0x0c]
    str     w12, [x20, #0x08]
    dsb     sy
    mov     w12, #0x0b
    strb    w12, [x20, #0x14]
    dsb     sy
    mov     w12, #1
    strh    w12, [x20, #0x16]
    dsb     sy
    ldrh    w16, [x20, #0x1e]
    mul     x17, x16, x15
    cmp     x14, #2
    b.lo    .L_smmu_net_reset_fail
    sub     x18, x14, #2
    cmp     x17, x18
    b.hi    .L_smmu_net_reset_fail
    add     x26, x26, x17

    adrp    x21, g_vq_desc
    add     x21, x21, :lo12:g_vq_desc
    adrp    x22, g_vq_avail
    add     x22, x22, :lo12:g_vq_avail
    adrp    x23, g_vq_used
    add     x23, x23, :lo12:g_vq_used
    adrp    x24, g_dma_buf
    add     x24, x24, :lo12:g_dma_buf
    ldr     x4, =0xdeadbeefcafebabe
    str     x4, [x24]

    str     x24, [x21, #0]
    mov     w12, #32
    str     w12, [x21, #8]
    strh    wzr, [x21, #12]
    strh    wzr, [x21, #14]

    strh    wzr, [x22, #0]
    mov     w12, #1
    strh    w12, [x22, #2]
    strh    wzr, [x22, #4]

    mov     x0, x21
    mov     x1, #64
    bl      dcache_clean_range
    mov     x0, x22
    mov     x1, #64
    bl      dcache_clean_range
    mov     x0, x23
    mov     x1, #64
    bl      dcache_civac_range
    mov     x0, x24
    mov     x1, #64
    bl      dcache_civac_range

    str     x21, [x20, #0x20]
    str     x22, [x20, #0x28]
    str     x23, [x20, #0x30]
    mov     w12, #1
    strh    w12, [x20, #0x1c]
    dsb     sy
    mov     w12, #0x0f
    strb    w12, [x20, #0x14]
    dsb     sy
    mov     w12, #1
    strh    w12, [x26, #0]
    dsb     sy

    mov     w5, #0x10000
.L_smmu_evt_poll:
    ldr     w4, [x19, #SMMUV3_EVTQ_PROD]
    cbnz    w4, .L_smmu_evt_got
    subs    w5, w5, #1
    b.ne    .L_smmu_evt_poll
    b       .L_smmu_net_reset_fail

.L_smmu_evt_got:
    adrp    x0, g_smmu_eventq
    add     x0, x0, :lo12:g_smmu_eventq
    mov     x1, #64
    bl      dcache_civac_range
    adrp    x2, g_smmu_eventq
    add     x2, x2, :lo12:g_smmu_eventq
    ldr     w4, [x2, #0]
    and     w4, w4, #0xff
    cmp     w4, #0x04
    b.ne    .L_smmu_net_reset_fail
    ldr     w4, [x2, #4]
    cmp     w4, w25
    b.ne    .L_smmu_net_reset_fail

    mov     x0, x24
    mov     x1, #64
    bl      dcache_civac_range
    ldr     x4, [x24]
    ldr     x5, =0xdeadbeefcafebabe
    cmp     x4, x5
    b.ne    .L_smmu_net_reset_fail

    strb    wzr, [x20, #0x14]
    dsb     sy

    adrp    x0, str_smmu_dma_ok
    add     x0, x0, :lo12:str_smmu_dma_ok
    bl      uart_puts
    adrp    x0, str_smmu_ok
    add     x0, x0, :lo12:str_smmu_ok
    bl      uart_puts
    mov     x0, #0
    b       .L_smmu_ret

.L_smmu_net_reset_fail:
    strb    wzr, [x20, #0x14]
    dsb     sy
.L_smmu_fail:
    mov     x0, #1
.L_smmu_ret:
    ldp     x25, x26, [sp, #64]
    ldp     x23, x24, [sp, #48]
    ldp     x21, x22, [sp, #32]
    ldp     x19, x20, [sp, #16]
    ldp     x29, x30, [sp], #80
    ret

.section .rodata, "a"
str_clrbhb:
    .asciz "[BRACE-VPHONE] CLRBHB_VAL="
str_clrbhb_waiver:
    .asciz "[BRACE-VPHONE] CLRBHB_TCG_WAIVER=1\r\n"
str_armv92_ok:
    .asciz "[BRACE-VPHONE] ARMV92_PARITY_OK\r\n"
str_wx_ok:
    .asciz "[BRACE-VPHONE] STAGE1_WX_OK\r\n"
str_mte_ok:
    .asciz "[BRACE-VPHONE] MTE_TAG_FAULT_CONTAINED_OK\r\n"
str_ramfb_ok:
    .asciz "[BRACE-VPHONE] RAMFB_FWCFG_DMA_OK\r\n"
str_ufs_ok:
    .asciz "[BRACE-VPHONE] UFS_UFSHCI_READY_OK\r\n"
str_sdhci_ok:
    .asciz "[BRACE-VPHONE] SDHCI_CTRL_READY_OK\r\n"
str_xhci_ok:
    .asciz "[BRACE-VPHONE] XHCI_CTRL_READY_OK\r\n"
str_tablet_ok:
    .asciz "[BRACE-VPHONE] VIRTIO_TABLET_READY_OK\r\n"
str_net_ok:
    .asciz "[BRACE-VPHONE] VIRTIO_NET_PCIE_OK\r\n"
str_smmu_dma_ok:
    .asciz "[BRACE-VPHONE] SMMUV3_DMA_ABORT_OK\r\n"
str_smmu_ok:
    .asciz "[BRACE-VPHONE] SMMUV3_BYPASS_OFF_OK\r\n"
str_all_ok:
    .asciz "[BRACE-VPHONE] ALL_VPHONE_CHECKS_PASSED\r\n"
str_fail_parity:
    .asciz "[BRACE-VPHONE] FAIL_ARMV92_PARITY\r\n"
str_fail_mte:
    .asciz "[BRACE-VPHONE] FAIL_MTE\r\n"
str_fail_ramfb:
    .asciz "[BRACE-VPHONE] FAIL_RAMFB\r\n"
str_fail_pcie:
    .asciz "[BRACE-VPHONE] FAIL_PCIE\r\n"
str_fail_smmu:
    .asciz "[BRACE-VPHONE] FAIL_SMMUV3\r\n"
str_exc:
    .asciz "[BRACE-VPHONE] UNEXPECTED_EXC "
str_exc_el2:
    .asciz "[BRACE-VPHONE] UNEXPECTED_EXC_EL2 "
str_nl:
    .asciz "\r\n"
str_etc_ramfb:
    .asciz "etc/ramfb"

.section .bss, "aw", %nobits
.balign 16
g_boot_el:
    .space 4
g_mte_fault_seen:
    .space 4
g_net_sid:
    .space 4
g_net_notify_len:
    .space 4
g_net_notify_mul:
    .space 4
.balign 8
g_entry_x0:
    .space 8
g_mte_expected_far:
    .space 8
g_mte_expected_elr:
    .space 8
g_net_common_cfg:
    .space 8
g_net_notify_base:
    .space 8
g_vcap_info:
    .space 32
.balign 16
g_fwcfg_dma:
    .space 16
.balign 64
g_fwcfg_buf:
    .space 128
.balign 8
g_bar_bases:
    .space 48
g_bar_sizes:
    .space 48
.balign 16384
g_smmu_strtab:
    .space 16384
.balign 4096
g_smmu_cmdq:
    .space 4096
.balign 4096
g_smmu_eventq:
    .space 4096
.balign 4096
g_vq_desc:
    .space 4096
.balign 4096
g_vq_avail:
    .space 4096
.balign 4096
g_vq_used:
    .space 4096
.balign 64
g_dma_buf:
    .space 64
