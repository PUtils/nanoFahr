SECTIONS {
  . = 0x100000;
  .text : { *(.text*) }
  .data : { *(.data*) *(.rdata*) }
  .bss : { *(.bss*) *(COMMON) }
  ___bss_end__ = .;
}
