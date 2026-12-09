(* From CakeML (github.com/CakeML/cakeml, branch wasm, commit 41bf4ae, compiler/wasm/wasm_sem_commonScript.sml), BSD 3-Clause
   licence: hol/wasm/README.md. Changes from that file are marked "nanoFahr:". *)
(*
  CWasm semantic components common to both the Big- & small- step semantics
  (wasmSem & wasm_smallstep resp.)
*)

Theory      wasm_sem_common
Ancestors   wasmLang ancillaryOps option arithmetic ffi
Libs        wordsLib

Datatype: value
  = I32 word32
  | I64 word64
End

Overload b2v = “(λ b. if b then I32 1w else I32 0w) : bool -> value”

Datatype: result
  = RInvalid
  (* RInvalid represents cases of going wrong
     that shouldn't happen in validated modules.
     ie, any "valid" CWasm module should never
     be evaluated to RInvalid *)
  | RBreak num
  | RReturn
  | RTrap
  | RNormal
  | RTimeout
  | RHalt (* corresponds to Halt and FinalFFI in stackLang sem *)
  | RFinal final_event (* nanoFahr: a host import that ended the program, as Pancake's FinalFFI *)
End
