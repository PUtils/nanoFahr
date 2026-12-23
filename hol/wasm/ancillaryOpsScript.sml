(* From CakeML (github.com/CakeML/cakeml, branch wasm, commit 41bf4ae, compiler/wasm/ancillaryOpsScript.sml), BSD 3-Clause
   licence: hol/wasm/README.md. nanoFahr: only the definitions wasmSem uses are kept; the LEB128 and binary-format parts, and the
   theorems, four of them cheated in the original, are left out. Changes are marked "nanoFahr:". *)
(*
  Some supporting operations
*)

Theory      ancillaryOps
Ancestors   byte words arithmetic list
Libs        wordsLib

Overload popcnt = “λ (w:α word). (n2w $ bit_count w): β word”
Overload onehot = “λ (w:α word). (b2w ((popcnt w):γ word = 1w)): β word”

(* Conversions/truncates/extends *)
Overload extend8s  = “λ (w:α word). sw2sw (w2w w:word8 ):β word”
Overload extend16s = “λ (w:α word). sw2sw (w2w w:word16):β word”
Overload extend32s = “λ (w:α word). sw2sw (w2w w:word32):β word”

Definition ctz_def: (* count trailing zeros *)
  (* nanoFahr: the case of 0w, where the formula, the original's whole definition, gives dimindex - 1. *)
  ctz (w:α word) : β word = if w = 0w then n2w (dimindex (:α)) else n2w (bit_count (w ⊕ (w-1w)) - 1)
End

Definition clz_def: (* count leading zeros *)
  clz (w:α word) : β word = ctz $ word_reverse w
End

Definition load_def:
  load (n:num) (i:word32) (offs:α word) (bs:word8 list) : (γ word # bool) =
    let ea = w2n i + w2n offs
    in
    ( word_of_bytes F 0w $ TAKE n $ DROP ea bs
    , ea + n <= LENGTH bs )
End

Definition store_def:
  store (payload:α word) (i:word32) (offs:β word) (m:word8 list) : (word8 list # bool) =
    let ea = w2n i + w2n offs   in
    let n  = dimindex(:α) DIV 8
    in
    ( TAKE ea m  ⧺  word_to_bytes payload F  ⧺  DROP (ea + n) m
    , ea + n ≤ LENGTH m)
End
