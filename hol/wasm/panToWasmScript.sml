(* pan_to_wasm: the Pancake the runner is written in, compiled to WebAssembly, for a web page. The subset is the one hol/vm/vm.pnk,
   float.pnk, fast.pnk and nfrun.pnk use: 64-bit words only, no structs, globals or exceptions; loads and stores of words and bytes;
   if, while, break, continue; calls that return one word; ExtCall. Anything else does not compile (NONE).

   Pancake's memory is the words from base to top. WebAssembly's is bytes from 0, so a Pancake address a is the WebAssembly address
   a - base, little endian, as Pancake's is with be = F. Every Pancake local, each Dec included, is a WebAssembly i64 local of its own,
   so a Dec that shadows a name needs nothing restored after it. A while is

     block [loop [cond; i64.eqz; br_if 1; body; br 0]]

   so break is a branch to the block and continue one to the loop, counted out through the ifs between. The theorems are in
   panToWasmProofScript.sml. *)
Theory panToWasm
Ancestors
  panLang wasmLang wasm_sem_common mlstring finite_map
Libs
  wordsLib

Datatype:
  ctxt = <| vars  : mlstring |-> num        (* each local's WebAssembly local index *)
          ; funcs : mlstring |-> num        (* each function's WebAssembly function index, after the imports *)
          ; ffis  : mlstring |-> num        (* each ExtCall name's import index *)
          ; base  : word64
          ; top   : word64
          |>
End

Definition i64c_def:
  i64c (w:word64) = Numeric (N_const64 Int w)
End

Definition bin64_def:
  bin64 op = Numeric (N_binary (op W64))
End

(* A Pancake address on the stack, as a WebAssembly one: a - base, wrapped to 32 bits. *)
Definition to_addr_def:
  to_addr (base:word64) =
    [i64c base; Numeric (N_binary (Sub Int W64)); Numeric (N_convert WrapI64)]
End

(* The i32 that a compare leaves, as the word Pancake's Cmp gives: 1w or 0w. *)
Definition widen_def:
  widen = Numeric (N_unary (ExtendI32_ Unsigned))
End

Definition compile_cmp_def:
  compile_cmp Equal    = [Numeric (N_compare (Eq Int W64))] ∧
  compile_cmp NotEqual = [Numeric (N_compare (Ne Int W64))] ∧
  compile_cmp Less     = [Numeric (N_compare (Lt_ Signed W64))] ∧
  compile_cmp NotLess  = [Numeric (N_compare (Ge_ Signed W64))] ∧
  compile_cmp Lower    = [Numeric (N_compare (Lt_ Unsigned W64))] ∧
  compile_cmp NotLower = [Numeric (N_compare (Ge_ Unsigned W64))] ∧
  compile_cmp Test     = [Numeric (N_binary (And W64)); Numeric (N_eqz W64)] ∧
  compile_cmp NotTest  = [Numeric (N_binary (And W64)); Numeric (N_eqz W64); Numeric (N_eqz W32)]
End

Definition compile_sh_def:
  compile_sh Lsl = Numeric (N_binary (Shl W64)) ∧
  compile_sh Lsr = Numeric (N_binary (Shr_ Unsigned W64)) ∧
  compile_sh Asr = Numeric (N_binary (Shr_ Signed W64)) ∧
  compile_sh Ror = Numeric (N_binary (Rotr W64))
End

(* The operators Pancake folds over a list, with the word each fold starts from. Sub takes exactly two. *)
Definition fold_op_def:
  fold_op And = SOME (Numeric (N_binary (And W64)), ¬0w:word64) ∧
  fold_op Add = SOME (Numeric (N_binary (Add Int W64)), 0w) ∧
  fold_op Or  = SOME (Numeric (N_binary (Or W64)), 0w) ∧
  fold_op Xor = SOME (Numeric (N_binary (Xor W64)), 0w) ∧
  fold_op _   = NONE
End

Definition compile_exp_def:
  (compile_exp c (Const w) = SOME [i64c w]) ∧
  (compile_exp c (Var Local v) =
     case FLOOKUP c.vars v of
     | SOME i => SOME [Variable (LocalGet (n2w i))]
     | NONE => NONE) ∧
  (compile_exp c (Load One e) =
     case compile_exp c e of
     | SOME is => SOME (is ++ to_addr c.base ++ [MemRead (Load Int W64 0w 0w)])
     | NONE => NONE) ∧
  (compile_exp c (LoadByte e) =
     case compile_exp c e of
     | SOME is => SOME (is ++ to_addr c.base ++ [MemRead (LoadNarrow I8x16 Unsigned W64 0w 0w)])
     | NONE => NONE) ∧
  (compile_exp c (Op Sub [e1; e2]) =
     case (compile_exp c e1, compile_exp c e2) of
     | (SOME is1, SOME is2) => SOME (is1 ++ is2 ++ [Numeric (N_binary (Sub Int W64))])
     | _ => NONE) ∧
  (compile_exp c (Op op es) =
     case (fold_op op, compile_exps c es) of
     | (SOME (ins, z), SOME iss) => SOME (i64c z :: FLAT (MAP (λis. is ++ [ins]) iss))
     | _ => NONE) ∧
  (compile_exp c (Panop Mul [e1; e2]) =
     case (compile_exp c e1, compile_exp c e2) of
     | (SOME is1, SOME is2) => SOME (is1 ++ is2 ++ [Numeric (N_binary (Mul Int W64))])
     | _ => NONE) ∧
  (compile_exp c (Cmp cmp e1 e2) =
     case (compile_exp c e1, compile_exp c e2) of
     | (SOME is1, SOME is2) => SOME (is1 ++ is2 ++ compile_cmp cmp ++ [widen])
     | _ => NONE) ∧
  (compile_exp c (Shift sh e1 e2) =
     case (compile_exp c e1, compile_exp c e2) of
     | (SOME is1, SOME is2) => SOME (is1 ++ is2 ++ [compile_sh sh])
     | _ => NONE) ∧
  (compile_exp c BaseAddr = SOME [i64c c.base]) ∧
  (compile_exp c TopAddr = SOME [i64c c.top]) ∧
  (compile_exp c BytesInWord = SOME [i64c 8w]) ∧
  (compile_exp c _ = NONE) ∧
  (compile_exps c [] = SOME []) ∧
  (compile_exps c (e::es) =
     case (compile_exp c e, compile_exps c es) of
     | (SOME is, SOME iss) => SOME (is :: iss)
     | _ => NONE)
Termination
  WF_REL_TAC ‘measure (λx. case x of INL (c,e) => exp_size (K 0) e | INR (c,es) => list_size (exp_size (K 0)) es)’
End

(* Where break and continue branch to, from here: NONE outside a loop. *)
Definition deeper_def:
  deeper (NONE:(num # num) option) = NONE ∧
  deeper (SOME (b,k)) = SOME (b + 1, k + 1)
End

(* compile_prog c l n p: p's code, and the next free local index, from n. *)
Definition compile_prog_def:
  (compile_prog c l n Skip = SOME ([], n)) ∧
  (compile_prog c l n (Annot _ _) = SOME ([], n)) ∧
  (compile_prog c l n Tick = SOME ([], n)) ∧
  (compile_prog c l n (Dec v One e p) =
     case (compile_exp c e, compile_prog (c with vars := c.vars |+ (v, n)) l (n + 1) p) of
     | (SOME is, SOME (ps, n')) => SOME (is ++ [Variable (LocalSet (n2w n))] ++ ps, n')
     | _ => NONE) ∧
  (compile_prog c l n (Assign Local v e) =
     case (FLOOKUP c.vars v, compile_exp c e) of
     | (SOME i, SOME is) => SOME (is ++ [Variable (LocalSet (n2w i))], n)
     | _ => NONE) ∧
  (compile_prog c l n (Store dst src) =
     case (compile_exp c dst, compile_exp c src) of
     | (SOME is1, SOME is2) => SOME (is1 ++ to_addr c.base ++ is2 ++ [MemWrite (Store Int W64 0w 0w)], n)
     | _ => NONE) ∧
  (compile_prog c l n (StoreByte dst src) =
     case (compile_exp c dst, compile_exp c src) of
     | (SOME is1, SOME is2) => SOME (is1 ++ to_addr c.base ++ is2 ++ [MemWrite (StoreNarrow I8x16 W64 0w 0w)], n)
     | _ => NONE) ∧
  (compile_prog c l n (Seq p1 p2) =
     case compile_prog c l n p1 of
     | SOME (is1, n1) =>
         (case compile_prog c l n1 p2 of
          | SOME (is2, n2) => SOME (is1 ++ is2, n2)
          | NONE => NONE)
     | NONE => NONE) ∧
  (compile_prog c l n (If e p1 p2) =
     case (compile_exp c e, compile_prog c (deeper l) n p1) of
     | (SOME is, SOME (is1, n1)) =>
         (case compile_prog c (deeper l) n1 p2 of
          | SOME (is2, n2) => SOME (is ++ [Numeric (N_eqz W64); If BlkNil is2 is1], n2)
          | NONE => NONE)
     | _ => NONE) ∧
  (compile_prog c l n (While e p) =
     case (compile_exp c e, compile_prog c (SOME (1, 0)) n p) of
     | (SOME is, SOME (body, n1)) =>
         SOME ([Block BlkNil [Loop BlkNil (is ++ [Numeric (N_eqz W64); BrIf 1w] ++ body ++ [Br 0w])]], n1)
     | _ => NONE) ∧
  (compile_prog c (SOME (b, k)) n Break = if b < dimword (:32) then SOME ([Br (n2w b)], n) else NONE) ∧
  (compile_prog c (SOME (b, k)) n Continue = if k < dimword (:32) then SOME ([Br (n2w k)], n) else NONE) ∧
  (compile_prog c l n (Return e) =
     case compile_exp c e of
     | SOME is => SOME (is ++ [Return], n)
     | NONE => NONE) ∧
  (compile_prog c l n (DecCall v One f args p) =
     case (FLOOKUP c.funcs f, compile_exps c args,
           compile_prog (c with vars := c.vars |+ (v, n)) l (n + 1) p) of
     | (SOME fi, SOME iss, SOME (ps, n')) =>
         SOME (FLAT iss ++ [Call (n2w fi); Variable (LocalSet (n2w n))] ++ ps, n')
     | _ => NONE) ∧
  (compile_prog c l n (Call (SOME (SOME (Local, v), NONE)) f args) =
     case (FLOOKUP c.vars v, FLOOKUP c.funcs f, compile_exps c args) of
     | (SOME i, SOME fi, SOME iss) => SOME (FLAT iss ++ [Call (n2w fi); Variable (LocalSet (n2w i))], n)
     | _ => NONE) ∧
  (compile_prog c l n (Call (SOME (NONE, NONE)) f args) =
     case (FLOOKUP c.funcs f, compile_exps c args) of
     | (SOME fi, SOME iss) => SOME (FLAT iss ++ [Call (n2w fi); Parametric Drop], n)
     | _ => NONE) ∧
  (compile_prog c l n (Call NONE f args) =
     case (FLOOKUP c.funcs f, compile_exps c args) of
     | (SOME fi, SOME iss) => SOME (FLAT iss ++ [Call (n2w fi); Return], n)
     | _ => NONE) ∧
  (compile_prog c l n (ExtCall name p1 l1 p2 l2) =
     case (FLOOKUP c.ffis name, compile_exps c [p1; l1; p2; l2]) of
     | (SOME fi, SOME [ip1; il1; ip2; il2]) =>
         SOME (ip1 ++ to_addr c.base ++ il1 ++ [Numeric (N_convert WrapI64)] ++
               ip2 ++ to_addr c.base ++ il2 ++ [Numeric (N_convert WrapI64)] ++ [Call (n2w fi)], n)
     | _ => NONE) ∧
  (compile_prog c l n _ = NONE)
End

(* A function of words that returns a word. Its parameters are its first locals, in order; its type is the module's type number
   LENGTH ps, that many i64 to one i64. Pancake's functions end with a return, so the end of the body is never reached. *)
Definition compile_func_def:
  compile_func c ps body =
    case compile_prog (c with vars := FEMPTY |++ ZIP (ps, GENLIST I (LENGTH ps))) NONE (LENGTH ps) body of
    | SOME (is, n) => SOME <| ftype := n2w (LENGTH ps); locals := REPLICATE (n - LENGTH ps) (Tnum Int W64);
                              body := is ++ [Unreachable] |>
    | NONE => NONE
End
