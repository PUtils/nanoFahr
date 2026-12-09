(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): the binary module for a program.

   wasm_module cov p is the bytes of a module whose one function is wfunc p.code_len cov p, the function wasm_run_correct is about.
   The encoding follows the WebAssembly Core Specification, Release 2.0, chapter 5 (Binary Format), and is trusted: nothing proves
   it against a decoder yet. Bytes are numbers below 256. The module imports the hand-over as function 0, nf.step, and the memory
   as nf.mem, and exports the function as run. *)
Theory wasmEmit
Ancestors
  list rich_list arithmetic words integer integer_word machine wasmCore wasmLower wasmIns wasmBlock wasmRun
Libs
  wordsLib intLib

val () = intLib.deprecate_int ();

(* ---- Values (5.2) ---- *)

(* u32 and the like: unsigned LEB128. *)
Definition leb_def:
  leb (n : num) = if n < 128 then [n] else (n MOD 128 + 128) :: leb (n DIV 128)
Termination
  WF_REL_TAC `measure I` >> rw [arithmeticTheory.DIV_LESS]
End

(* sN: signed LEB128, at most k bytes, which for i32 is 5 and for i64 10. *)
Definition sleb_def:
  sleb 0 (i : int) = [] /\
  sleb (SUC k) i =
    let b = Num (i % 128) ; r = i / 128 in
      if (r = 0 /\ b < 64) \/ (r = -1 /\ 64 <= b) then [b] else (b + 128) :: sleb k r
End

Definition vec_def:
  vec (xs : num list list) = leb (LENGTH xs) ++ FLAT xs
End

Definition name_def:
  name (s : num list) = leb (LENGTH s) ++ s
End

(* ---- Types (5.3) ---- *)

Definition vt_def:
  vt T_i32 = 0x7Fn /\ vt T_i64 = 0x7En
End

Definition bt_def:
  bt BNone = [0x40n] /\ bt (BVal t) = [vt t]
End

(* ---- Instructions (5.4) ---- *)

Definition memarg_def:
  memarg (off : num) = [0n] ++ leb off
End

Definition load_op_def:
  load_op T_i32 = 0x28n /\ load_op T_i64 = 0x29n
End

Definition loadn_op_def:
  loadn_op T_i32 8 S = 0x2Cn /\ loadn_op T_i32 8 U = 0x2Dn /\
  loadn_op T_i32 16 S = 0x2En /\ loadn_op T_i32 16 U = 0x2Fn /\
  loadn_op T_i64 8 S = 0x30n /\ loadn_op T_i64 8 U = 0x31n /\
  loadn_op T_i64 16 S = 0x32n /\ loadn_op T_i64 16 U = 0x33n /\
  loadn_op T_i64 32 S = 0x34n /\ loadn_op T_i64 32 U = 0x35n /\
  loadn_op _ _ _ = 0x00n
End

Definition store_op_def:
  store_op T_i32 = 0x36n /\ store_op T_i64 = 0x37n
End

Definition storen_op_def:
  storen_op T_i32 8 = 0x3An /\ storen_op T_i32 16 = 0x3Bn /\
  storen_op T_i64 8 = 0x3Cn /\ storen_op T_i64 16 = 0x3Dn /\ storen_op T_i64 32 = 0x3En /\
  storen_op _ _ = 0x00n
End

Definition relop_num_def:
  relop_num Eq = 0n /\ relop_num Ne = 1 /\ relop_num LtS = 2 /\ relop_num LtU = 3 /\ relop_num GtS = 4 /\
  relop_num GtU = 5 /\ relop_num LeS = 6 /\ relop_num LeU = 7 /\ relop_num GeS = 8 /\ relop_num GeU = 9
End

Definition binop_num_def:
  binop_num Add = 0n /\ binop_num Sub = 1 /\ binop_num Mul = 2 /\ binop_num DivS = 3 /\ binop_num DivU = 4 /\
  binop_num RemS = 5 /\ binop_num RemU = 6 /\ binop_num And = 7 /\ binop_num Or = 8 /\ binop_num Xor = 9 /\
  binop_num Shl = 10 /\ binop_num ShrS = 11 /\ binop_num ShrU = 12
End

Definition ext_op_def:
  ext_op T_i32 Ext8S = 0xC0n /\ ext_op T_i32 Ext16S = 0xC1n /\
  ext_op T_i64 Ext8S = 0xC2n /\ ext_op T_i64 Ext16S = 0xC3n /\ ext_op T_i64 Ext32S = 0xC4n /\
  ext_op _ _ = 0x00n
End

Definition cvt_op_def:
  cvt_op WrapI64 = 0xA7n /\ cvt_op ExtendI32S = 0xACn /\ cvt_op ExtendI32U = 0xADn
End

(* The administrative instructions, trap, invoke and label, are not in code; they encode to nothing. *)
Definition enc_def:
  (enc Unreachable = [0x00n]) /\
  (enc Nop = [0x01]) /\
  (enc Drop = [0x1A]) /\
  (enc Select = [0x1B]) /\
  (enc (Block b is) = 0x02 :: bt b ++ encs is ++ [0x0B]) /\
  (enc (Loop b is) = 0x03 :: bt b ++ encs is ++ [0x0B]) /\
  (enc (If b is1 is2) = 0x04 :: bt b ++ encs is1 ++ (if is2 = [] then [] else 0x05 :: encs is2) ++ [0x0B]) /\
  (enc (Br l) = 0x0C :: leb l) /\
  (enc (BrIf l) = 0x0D :: leb l) /\
  (enc (BrTable ls l) = 0x0E :: vec (MAP leb ls) ++ leb l) /\
  (enc (Call x) = 0x10 :: leb x) /\
  (enc (LocalGet x) = 0x20 :: leb x) /\
  (enc (LocalSet x) = 0x21 :: leb x) /\
  (enc (LocalTee x) = 0x22 :: leb x) /\
  (enc (Load t off) = load_op t :: memarg off) /\
  (enc (LoadN t n sx off) = loadn_op t n sx :: memarg off) /\
  (enc (Store t off) = store_op t :: memarg off) /\
  (enc (StoreN t n off) = storen_op t n :: memarg off) /\
  (enc (Const (I32 w)) = 0x41 :: sleb 5 (w2i w)) /\
  (enc (Const (I64 w)) = 0x42 :: sleb 10 (w2i w)) /\
  (enc (Eqz T_i32) = [0x45]) /\
  (enc (Eqz T_i64) = [0x50]) /\
  (enc (Relop T_i32 r) = [0x46 + relop_num r]) /\
  (enc (Relop T_i64 r) = [0x51 + relop_num r]) /\
  (enc (Binop T_i32 b) = [0x6A + binop_num b]) /\
  (enc (Binop T_i64 b) = [0x7C + binop_num b]) /\
  (enc (Extend t e) = [ext_op t e]) /\
  (enc (Cvt c) = [cvt_op c]) /\
  (enc Trap = []) /\
  (enc (Invoke _) = []) /\
  (enc (Label _ _ _) = []) /\
  (encs [] = []) /\
  (encs (i :: is) = enc i ++ encs is)
End

(* ---- Modules (5.5) ---- *)

Definition section_def:
  section (id : num) (bs : num list) = id :: leb (LENGTH bs) ++ bs
End

Definition functype_enc_def:
  functype_enc (ft : functype) = 0x60n :: vec (MAP (\t. [vt t]) ft.params) ++ vec (MAP (\t. [vt t]) ft.results)
End

(* One local declaration for each local: legal, if not the shortest. *)
Definition code_enc_def:
  code_enc (f : func) =
    let c = vec (MAP (\t. [1n; vt t]) f.flocals) ++ encs f.fbody ++ [0x0Bn] in leb (LENGTH c) ++ c
End

(* "nf", "step", "mem", "run" *)
Definition enc_module_def:
  enc_module (f : func) =
    [0x00n; 0x61; 0x73; 0x6D; 0x01; 0x00; 0x00; 0x00] ++
    section 1 (vec [functype_enc <| params := [T_i32] ; results := [] |>; functype_enc f.ftype]) ++
    section 2 (vec [name [110; 102] ++ name [115; 116; 101; 112] ++ [0x00; 0x00];
                    name [110; 102] ++ name [109; 101; 109] ++ [0x02; 0x00; 0x01]]) ++
    section 3 (vec [[1]]) ++
    section 7 (vec [name [114; 117; 110] ++ [0x00; 0x01]]) ++
    section 10 (vec [code_enc f])
End

Definition wasm_module_def:
  wasm_module cov p = enc_module (wfunc p.code_len cov p)
End

(* The import's type is the one wasm_run_correct calls it at. *)
Theorem w_imports_type:
  w_imports = [<| params := [T_i32] ; results := [] |>] /\ (wfunc nb cov p).ftype = <| params := [T_i32] ; results := [] |>
Proof
  simp [w_imports_def, wfunc_def]
QED
