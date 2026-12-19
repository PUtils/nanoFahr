/* Where a memory of p pages of 64 KiB is in nfrun.wasm: p twice, at each of the first two, in three bytes of unsigned LEB128, and
   65536 * p at the third, in five bytes of signed LEB128. Written by nfrunWasmBytesScript.sml, whose theorem is about every p. */
#define NFRUN_WASM_PAGES_AT 199
#define NFRUN_WASM_MOST_PAGES_AT 202
#define NFRUN_WASM_TOP_AT 1049
