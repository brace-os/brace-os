ENTRY(_start)

PHDRS
{
  rx PT_LOAD FLAGS(5);
  ro PT_LOAD FLAGS(4);
  rw PT_LOAD FLAGS(6);
}

SECTIONS
{
  . = 0x40080000;

  .text : ALIGN(4096)
  {
    __text_start = .;
    KEEP(*(.text.boot))
    *(.text .text.*)
    . = ALIGN(4096);
    __text_end = .;
  } :rx

  . = ALIGN(4096);

  .rodata : ALIGN(4096)
  {
    __rodata_start = .;
    *(.rodata .rodata.*)
    . = ALIGN(4096);
    __rodata_end = .;
  } :ro

  . = ALIGN(4096);

  .data : ALIGN(4096)
  {
    __rw_start = .;
    *(.data .data.*)
  } :rw

  . = ALIGN(4096);

  .bss (NOLOAD) : ALIGN(4096)
  {
    __bss_start = .;
    *(.bss .bss.*)
    *(COMMON)
    . = ALIGN(16);
    __stack_bottom = .;
    . += 0x10000;
    __stack_top = .;
    . = ALIGN(4096);
    __pt_l0 = .;
    . += 4096;
    __pt_l1_low = .;
    . += 4096;
    __pt_l2_ram = .;
    . += 4096;
    __pt_l3_img = .;
    . += 4096;
    __bss_end = .;
    __rw_end = .;
  } :rw

  .bss.mte (NOLOAD) : ALIGN(2097152)
  {
    __mte_block_start = .;
    . += 2097152;
    __mte_block_end = .;
  } :rw

  __fb_base = 0x44000000;
  __fb_size = 1080 * 2400 * 4;
  __ram_end = 0x50000000;

  ASSERT(__text_end <= __rodata_start, "text overlaps rodata")
  ASSERT(__rodata_end <= __rw_start, "rodata overlaps rw")
  ASSERT(__bss_end <= 0x40200000, "bss overflows l3 window")
  ASSERT(__mte_block_end <= __fb_base, "bss overflows framebuffer")
  ASSERT(__fb_base + __fb_size <= __ram_end, "framebuffer overflows ram")

  /DISCARD/ :
  {
    *(.eh_frame*)
    *(.note*)
    *(.comment*)
  }
}
