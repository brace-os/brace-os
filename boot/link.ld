OUTPUT_FORMAT("elf64-littleaarch64")
OUTPUT_ARCH(aarch64)
ENTRY(_start)

__boot_phys_base   = 0x40080000;
__kernel_virt_base = 0xFFFF800040080000;
__va_offset        = __kernel_virt_base - __boot_phys_base;

PHDRS
{
    rx PT_LOAD FLAGS(5);
    ro PT_LOAD FLAGS(4);
    rw PT_LOAD FLAGS(6);
}

SECTIONS
{
    . = __kernel_virt_base;

    __rx_start = .;
    .text : AT(ADDR(.text) - __va_offset)
    {
        KEEP(*(.text.boot))
        . = ALIGN(2048);
        __vectors_base = .;
        KEEP(*(.vectors))
        . = ALIGN(4096);
        __el0_code_start = .;
        KEEP(*(.text.el0))
        . = ALIGN(4096);
        __el0_code_end = .;
        *(.text .text.*)
    } :rx
    . = ALIGN(4096);
    __rx_end = .;

    __ro_start = .;
    .rodata : AT(ADDR(.rodata) - __va_offset)
    {
        *(.rodata .rodata.*)
    } :ro
    . = ALIGN(4096);
    __ro_end = .;

    __rw_start = .;
    .data : AT(ADDR(.data) - __va_offset)
    {
        *(.data .data.*)
    } :rw

    .bss (NOLOAD) : AT(ADDR(.bss) - __va_offset)
    {
        . = ALIGN(16);
        __bss_start = .;
        *(.bss .bss.*)
        *(COMMON)
        . = ALIGN(16);
        __bss_end = .;

        . = ALIGN(4096);
        __pt_pool_start = .;
        . += 0x10000;
        __pt_pool_end = .;

        . = ALIGN(4096);
        __percpu0_base = .;
        . += 0x1000;
        __percpu0_end = .;

        . = ALIGN(4096);
        __stack_guard = .;
        . += 0x1000;
        __stack_bottom = .;
        . += 0x10000;
        . = ALIGN(16);
        __stack_top = .;

        . = ALIGN(4096);
        __user_pt_pool_start = .;
        . += 0x4000;
        __user_pt_pool_end = .;

        . = ALIGN(4096);
        __el0_stack_bottom = .;
        . += 0x1000;
        __el0_stack_top = .;

        . = ALIGN(4096);
        __percpu123_base = .;
        . += 0x3000;
        __percpu123_end = .;

        . = ALIGN(4096);
        __sec_stack_guard1 = .;
        . += 0x1000;
        __sec_stack_bottom1 = .;
        . += 0x4000;
        . = ALIGN(16);
        __sec_stack_top1 = .;

        . = ALIGN(4096);
        __sec_stack_guard2 = .;
        . += 0x1000;
        __sec_stack_bottom2 = .;
        . += 0x4000;
        . = ALIGN(16);
        __sec_stack_top2 = .;

        . = ALIGN(4096);
        __sec_stack_guard3 = .;
        . += 0x1000;
        __sec_stack_bottom3 = .;
        . += 0x4000;
        . = ALIGN(16);
        __sec_stack_top3 = .;
    } :rw
    . = ALIGN(4096);
    __rw_end = .;

    ASSERT(__rw_end <= __kernel_virt_base + 0x180000, "kernel image exceeds 2 MiB L3 boot window")

    /DISCARD/ :
    {
        *(.comment)
        *(.note .note.*)
        *(.eh_frame .eh_frame.*)
        *(.ARM.exidx .ARM.exidx.*)
    }
}
