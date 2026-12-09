(* The WebAssembly that backend W emits, and what it does: TRUSTED (docs/design/translator-wasm.md, "What is trusted").

   A transcription of the reduction rules of the WebAssembly Core Specification, Release 2.0, chapter 4 (Execution), for the
   instructions listed below and nothing else. Each rule here names the rule it transcribes; the specification's own sources are
   github.com/WebAssembly/spec, branch wg-2.0, document/core/exec/instructions.rst, numerics.rst and runtime.rst. Nothing here is
   proved; it is what the backend's theorems are about, and it is right if it says what those rules say.

   The subset:
   - values: i32 and i64 only (no floats, vectors or references);
   - numeric: t.const; i64 and i32 add, sub, mul, div_u, div_s, rem_u, rem_s, and, or, xor, shl, shr_u, shr_s; eqz; eq, ne, lt_u,
     lt_s, gt_u, gt_s, le_u, le_s, ge_u, ge_s; extend8_s, extend16_s, extend32_s; i32.wrap_i64, i64.extend_i32_u, i64.extend_i32_s;
   - parametric: drop, select (untyped);
   - variable: local.get, local.set, local.tee;
   - memory: t.load, t.loadN_sx, t.store, t.storeN on memory 0, whose alignment hint has no meaning in execution and is left out;
   - control: nop, unreachable, block, loop, if, br, br_if, br_table, call of an imported function;
   - block types with no parameters and at most one result.

   How it is cut down, and why each cut is safe:
   - One activation. The function the host calls is the only defined function, and it calls only imports, so there is one frame and
     no frame_n{F} ... end: the configuration holds the frame's locals. The frame rules of the evaluation contexts are then the
     identity, and the function returns when its instructions are values, as frame_n{F} val^n end -> val^n.
   - The store is memory 0's bytes and the host's own state, 'h, which is what a host function may change besides the store.
   - Function addresses are the import indices: call x is invoke x for x below the number of imports. A call of anything else is
     outside the subset, and the step function has no step for it.
   - Validation is not modelled. A configuration that validation would rule out (a missing operand, an operand of the wrong type,
     a local index out of range, a branch to no label) has no step here: `wstep` gives NONE, the same as for a finished
     configuration. The backend's theorems show its code never reaches one. A module that fails validation is refused by the engine
     and does not run at all.

   The spec's reduction is a relation; for this subset it is a function, since a configuration splits into an evaluation context
   and a redex in at most one way (runtime.rst, "Evaluation Contexts", the note), and the only non-deterministic part, the host
   function, is a parameter here: `hf`, a function, so any one deterministic host. A theorem that holds for every hf satisfying
   some hypothesis holds for whichever result a non-deterministic host picks. *)
Theory wasmCore
Ancestors
  words list rich_list integer_word
Libs
  wordsLib

(* ---- Syntax (structure.rst; the binary format is not modelled here) ---- *)

Datatype: valtype = T_i32 | T_i64
End

(* t.const c: the values of the subset. *)
Datatype: value = I32 word32 | I64 word64
End

(* blocktype: [] -> [] or [] -> [t]. *)
Datatype: blocktype = BNone | BVal valtype
End

Datatype: sx = U | S
End

Datatype: ibinop = Add | Sub | Mul | DivU | DivS | RemU | RemS | And | Or | Xor | Shl | ShrU | ShrS
End

Datatype: irelop = Eq | Ne | LtU | LtS | GtU | GtS | LeU | LeS | GeU | GeS
End

(* t.extendN_s; extend32_s is i64's only. *)
Datatype: iextend = Ext8S | Ext16S | Ext32S
End

Datatype: cvtop = WrapI64 | ExtendI32U | ExtendI32S
End

Datatype: functype = <| params : valtype list ; results : valtype list |>
End

(* Trap, Invoke and Label are the spec's administrative instructions trap, invoke a and label_n{instr*} instr* end. *)
Datatype:
  instr = Unreachable
        | Nop
        | Drop
        | Select
        | Block blocktype (instr list)
        | Loop blocktype (instr list)
        | If blocktype (instr list) (instr list)
        | Br num
        | BrIf num
        | BrTable (num list) num
        | Call num
        | LocalGet num
        | LocalSet num
        | LocalTee num
        | Load valtype num                 (* t.load, memarg.offset *)
        | LoadN valtype num sx num         (* t.loadN_sx: N in bits (8, 16, 32), sx, memarg.offset *)
        | Store valtype num                (* t.store, memarg.offset *)
        | StoreN valtype num num           (* t.storeN: N in bits, memarg.offset *)
        | Const value                      (* t.const c *)
        | Eqz valtype
        | Relop valtype irelop
        | Binop valtype ibinop
        | Extend valtype iextend
        | Cvt cvtop
        | Trap
        | Invoke num
        | Label num (instr list) (instr list)
End

(* The defined function: its type, its locals' types and its body. *)
Datatype: func = <| ftype : functype ; flocals : valtype list ; fbody : instr list |>
End

(* ---- Numerics (numerics.rst, "Integer Operations"), on N-bit words ---- *)

(* signed_N(i) is w2i; signed_N^-1 is i2w. Partial operators give NONE, the spec's empty set. *)
Definition ibinop_def:
  ibinop Add (x : 'a word) y = SOME (x + y) /\
  ibinop Sub x y = SOME (x - y) /\
  ibinop Mul x y = SOME (x * y) /\
  (* idiv_u: undefined at 0, else trunc(i1 / i2) *)
  ibinop DivU x y = (if y = 0w then NONE else SOME (n2w (w2n x DIV w2n y))) /\
  (* idiv_s: undefined at 0, and where signed(i1) / signed(i2) = 2^(N-1), written multiplied out *)
  ibinop DivS x y =
    (if y = 0w then NONE
     else if w2i x = w2i y * 2 ** (dimindex (:'a) - 1) then NONE
     else SOME (i2w (w2i x quot w2i y))) /\
  (* irem_u: i1 - i2 * trunc(i1 / i2) *)
  ibinop RemU x y = (if y = 0w then NONE else SOME (n2w (w2n x - w2n y * (w2n x DIV w2n y)))) /\
  (* irem_s: signed^-1(j1 - j2 * trunc(j1 / j2)); HOL's quot truncates toward zero *)
  ibinop RemS x y = (if y = 0w then NONE else SOME (i2w (w2i x - w2i y * (w2i x quot w2i y)))) /\
  ibinop And x y = SOME (word_and x y) /\
  ibinop Or x y = SOME (word_or x y) /\
  ibinop Xor x y = SOME (word_xor x y) /\
  (* ishl, ishr_u, ishr_s: the shift amount is i2 mod N *)
  ibinop Shl x y = SOME (word_lsl x (w2n y MOD dimindex (:'a))) /\
  ibinop ShrU x y = SOME (word_lsr x (w2n y MOD dimindex (:'a))) /\
  ibinop ShrS x y = SOME (word_asr x (w2n y MOD dimindex (:'a)))
End

(* bool_N(c): 1 if c, else 0, as an i32. *)
Definition b32_def:
  b32 b = if b then (1w : word32) else 0w
End

Definition irelop_def:
  irelop Eq (x : 'a word) y = (x = y) /\
  irelop Ne x y = (x <> y) /\
  irelop LtU x y = (w2n x < w2n y) /\
  irelop LtS x y = (w2i x < w2i y) /\
  irelop GtU x y = (w2n x > w2n y) /\
  irelop GtS x y = (w2i x > w2i y) /\
  irelop LeU x y = (w2n x <= w2n y) /\
  irelop LeS x y = (w2i x <= w2i y) /\
  irelop GeU x y = (w2n x >= w2n y) /\
  irelop GeS x y = (w2i x >= w2i y)
End

(* iextendM_s(i) = extend^s_{M,N}(i mod 2^M), and extend^s_{M,N}(i) = signed_N^-1(signed_M(i)). *)
Definition signed_m_def:
  signed_m (m : num) (n : num) : int = if n < 2 ** (m - 1) then &n else &n - &(2 ** m)
End

Definition iextend_def:
  iextend Ext8S (x : 'a word) = (i2w (signed_m 8 (w2n x MOD 2 ** 8)) : 'a word) /\
  iextend Ext16S x = i2w (signed_m 16 (w2n x MOD 2 ** 16)) /\
  iextend Ext32S x = i2w (signed_m 32 (w2n x MOD 2 ** 32))
End

(* Typed: NONE where validation would refuse the operands, SOME NONE for a trap, SOME (SOME v) for a result. *)
Definition binop_def:
  binop T_i32 op (I32 x) (I32 y) = SOME (OPTION_MAP I32 (ibinop op x y)) /\
  binop T_i64 op (I64 x) (I64 y) = SOME (OPTION_MAP I64 (ibinop op x y)) /\
  binop _ _ _ _ = NONE
End

Definition relop_def:
  relop T_i32 op (I32 x) (I32 y) = SOME (I32 (b32 (irelop op x y))) /\
  relop T_i64 op (I64 x) (I64 y) = SOME (I32 (b32 (irelop op x y))) /\
  relop _ _ _ _ = NONE
End

(* ieqz *)
Definition eqz_def:
  eqz T_i32 (I32 x) = SOME (I32 (b32 (x = 0w))) /\
  eqz T_i64 (I64 x) = SOME (I32 (b32 (x = 0w))) /\
  eqz _ _ = NONE
End

Definition extend_def:
  extend T_i32 Ext8S (I32 x) = SOME (I32 (iextend Ext8S x)) /\
  extend T_i32 Ext16S (I32 x) = SOME (I32 (iextend Ext16S x)) /\
  extend T_i64 e (I64 x) = SOME (I64 (iextend e x)) /\
  extend _ _ _ = NONE
End

(* wrap_{64,32}(i) = i mod 2^32; extend^u_{32,64}(i) = i; extend^s_{32,64}(i) = signed_64^-1(signed_32(i)). *)
Definition cvt_def:
  cvt WrapI64 (I64 x) = SOME (I32 (n2w (w2n x MOD 2 ** 32))) /\
  cvt ExtendI32U (I32 x) = SOME (I64 (n2w (w2n x))) /\
  cvt ExtendI32S (I32 x) = SOME (I64 (i2w (w2i x))) /\
  cvt _ _ = NONE
End

(* ---- Memory (instructions.rst, "Memory Instructions"; numerics.rst, bytes_t) ---- *)

(* |t| / 8 *)
Definition tbytes_def:
  tbytes T_i32 = 4n /\ tbytes T_i64 = 8n
End

(* The integer whose little-endian bytes these are: bytes_iN(n) = b*. *)
Definition le_num_def:
  le_num [] = 0n /\
  le_num ((b : word8) :: bs) = w2n b + 256 * le_num bs
End

(* bytes_iN(i), for k = N / 8 bytes: the low byte first. *)
Definition le_bytes_def:
  le_bytes (k : num) (n : num) = GENLIST (\j. (n2w (n DIV 256 ** j) : word8)) k
End

(* t.const c for which bytes_t(c) = b*. *)
Definition load_val_def:
  load_val T_i32 bs = I32 (n2w (le_num bs)) /\
  load_val T_i64 bs = I64 (n2w (le_num bs))
End

(* t.const extend^sx_{N,|t|}(n) *)
Definition load_ext_def:
  load_ext t (nb : num) sx (n : num) =
    case sx of
    | U => (case t of T_i32 => I32 (n2w n) | T_i64 => I64 (n2w n))
    | S => (case t of T_i32 => I32 (i2w (signed_m nb n)) | T_i64 => I64 (i2w (signed_m nb n)))
End

Definition val_num_def:
  val_num (I32 x) = w2n x /\ val_num (I64 x) = w2n x
End

Definition val_type_def:
  val_type (I32 _) = T_i32 /\ val_type (I64 _) = T_i64
End

(* mem.data[ea : k] = bs *)
Definition write_mem_def:
  write_mem (ea : num) (bs : word8 list) (m : word8 list) = TAKE ea m ++ bs ++ DROP (ea + LENGTH bs) m
End

(* ---- Configurations (runtime.rst, "Configurations") ---- *)

(* The frame's locals, memory 0's data, and the host's own state. *)
Datatype: cfg = <| locals : value list ; mem : word8 list ; host : 'h |>
End

(* A host function, called with the import's index, its arguments in order, the memory and the host's state. NONE: it diverges
   (invoke a -> invoke a). SOME (m, h, NONE): it traps. SOME (m, h, SOME vs): it returns vs. *)
Type hostfn = ``: num -> value list -> word8 list -> 'h -> (word8 list # 'h # value list option) option``

(* What an instruction does with the operand stack (top first): the new configuration, the new stack and what takes the
   instruction's place; a branch; or nothing, where validation would refuse the configuration. *)
Datatype: out = Go ('h cfg) (value list) (instr list) | GoBr num | GoStuck
End

Definition bt_arity_def:
  bt_arity BNone = 0n /\ bt_arity (BVal _) = 1n
End

Definition step_instr_def:
  step_instr (imports : functype list) (hf : 'h hostfn) (c : 'h cfg) e (st : value list) =
    case e of
    (* nop -> e *)
    | Nop => Go c st []
    (* unreachable -> trap *)
    | Unreachable => Go c st [Trap]
    (* val drop -> e *)
    | Drop => (case st of v :: st' => Go c st' [] | _ => GoStuck)
    (* val1 val2 (i32.const c) select -> val1 if c <> 0, else val2 *)
    | Select => (case st of I32 x :: v2 :: v1 :: st' => Go c ((if x <> 0w then v1 else v2) :: st') [] | _ => GoStuck)
    (* block bt instr* end -> label_n{} instr* end, with m = 0 *)
    | Block bt is => Go c st [Label (bt_arity bt) [] is]
    (* loop bt instr* end -> label_0{loop bt instr* end} instr* end *)
    | Loop bt is => Go c st [Label 0 [Loop bt is] is]
    (* (i32.const c) if bt instr1* else instr2* end -> block bt instr1* end if c <> 0, else block bt instr2* end *)
    | If bt is1 is2 => (case st of I32 x :: st' => Go c st' [Block bt (if x <> 0w then is1 else is2)] | _ => GoStuck)
    (* br l: reduced by the label it names (red, below) *)
    | Br l => GoBr l
    (* (i32.const c) br_if l -> br l if c <> 0, else e *)
    | BrIf l => (case st of I32 x :: st' => Go c st' (if x <> 0w then [Br l] else []) | _ => GoStuck)
    (* (i32.const i) br_table l* lN -> br l_i if i < |l*|, else br lN *)
    | BrTable ls ln =>
        (case st of I32 x :: st' => Go c st' [Br (if w2n x < LENGTH ls then EL (w2n x) ls else ln)] | _ => GoStuck)
    (* call x -> invoke a, with a = x for an import *)
    | Call x => if x < LENGTH imports then Go c st [Invoke x] else GoStuck
    (* val^n (invoke a) -> result, for a host function of type [t1^n] -> [t2^m]; or invoke a again when it diverges *)
    | Invoke x =>
        if x < LENGTH imports /\ LENGTH (EL x imports).params <= LENGTH st then
          let n = LENGTH (EL x imports).params in
          case hf x (REVERSE (TAKE n st)) c.mem c.host of
          | NONE => Go c st [Invoke x]
          | SOME (m', h', NONE) => Go (c with <| mem := m' ; host := h' |>) (DROP n st) [Trap]
          | SOME (m', h', SOME vs) => Go (c with <| mem := m' ; host := h' |>) (REVERSE vs ++ DROP n st) []
        else GoStuck
    (* local.get x -> val, F.locals[x] = val *)
    | LocalGet x => if x < LENGTH c.locals then Go c (EL x c.locals :: st) [] else GoStuck
    (* val local.set x -> e, with F.locals[x] := val *)
    | LocalSet x =>
        (case st of v :: st' => if x < LENGTH c.locals then Go (c with locals := LUPDATE v x c.locals) st' [] else GoStuck
                  | _ => GoStuck)
    (* val local.tee x -> val val local.set x *)
    | LocalTee x => (case st of v :: st' => Go c (v :: v :: st') [LocalSet x] | _ => GoStuck)
    (* (i32.const i) t.load memarg -> t.const c, ea = i + offset, if ea + |t|/8 <= |data|; else trap *)
    | Load t off =>
        (case st of
         | I32 i :: st' =>
             let ea = w2n i + off in
             if ea + tbytes t <= LENGTH c.mem then Go c (load_val t (TAKE (tbytes t) (DROP ea c.mem)) :: st') []
             else Go c st' [Trap]
         | _ => GoStuck)
    (* (i32.const i) t.loadN_sx memarg -> t.const extend^sx_{N,|t|}(n), bytes_iN(n) = data[ea : N/8]; else trap *)
    | LoadN t nb sx off =>
        (case st of
         | I32 i :: st' =>
             let ea = w2n i + off in
             if ea + nb DIV 8 <= LENGTH c.mem then
               Go c (load_ext t nb sx (le_num (TAKE (nb DIV 8) (DROP ea c.mem))) :: st') []
             else Go c st' [Trap]
         | _ => GoStuck)
    (* (i32.const i) (t.const c) t.store memarg -> e, with data[ea : |t|/8] = bytes_t(c); else trap *)
    | Store t off =>
        (case st of
         | v :: I32 i :: st' =>
             if val_type v <> t then GoStuck
             else
               let ea = w2n i + off in
               if ea + tbytes t <= LENGTH c.mem then
                 Go (c with mem := write_mem ea (le_bytes (tbytes t) (val_num v)) c.mem) st' []
               else Go c st' [Trap]
         | _ => GoStuck)
    (* (i32.const i) (t.const c) t.storeN memarg -> e, with data[ea : N/8] = bytes_iN(wrap_{|t|,N}(c)); else trap *)
    | StoreN t nb off =>
        (case st of
         | v :: I32 i :: st' =>
             if val_type v <> t then GoStuck
             else
               let ea = w2n i + off in
               if ea + nb DIV 8 <= LENGTH c.mem then
                 Go (c with mem := write_mem ea (le_bytes (nb DIV 8) (val_num v MOD 2 ** nb)) c.mem) st' []
               else Go c st' [Trap]
         | _ => GoStuck)
    (* t.const c1 t.const c2 t.binop -> t.const c if c in binop_t(c1, c2), else trap *)
    | Binop t op =>
        (case st of
         | v2 :: v1 :: st' =>
             (case binop t op v1 v2 of
              | SOME (SOME v) => Go c (v :: st') []
              | SOME NONE => Go c st' [Trap]
              | NONE => GoStuck)
         | _ => GoStuck)
    (* t.const c1 t.const c2 t.relop -> i32.const relop_t(c1, c2) *)
    | Relop t op =>
        (case st of
         | v2 :: v1 :: st' => (case relop t op v1 v2 of SOME v => Go c (v :: st') [] | NONE => GoStuck)
         | _ => GoStuck)
    (* t.const c t.eqz -> i32.const eqz_t(c) *)
    | Eqz t => (case st of v :: st' => (case eqz t v of SOME v' => Go c (v' :: st') [] | NONE => GoStuck) | _ => GoStuck)
    (* t.const c t.extendN_s -> t.const extendN_s(c) *)
    | Extend t e => (case st of v :: st' => (case extend t e v of SOME v' => Go c (v' :: st') [] | NONE => GoStuck)
                                | _ => GoStuck)
    (* t1.const c t2.cvtop_t1 -> t2.const cvtop(c) *)
    | Cvt op => (case st of v :: st' => (case cvt op v of SOME v' => Go c (v' :: st') [] | NONE => GoStuck) | _ => GoStuck)
    (* values, trap and labels are handled by red *)
    | Const _ => GoStuck
    | Trap => GoStuck
    | Label _ _ _ => GoStuck
End

(* ---- One reduction step (instructions.rst; runtime.rst, "Block Contexts" and "Evaluation Contexts") ---- *)

(* The result of reducing an instruction sequence, given the values to its left (top first):
   RStep: one step, to this configuration and sequence;
   RBreak l st: its redex is br l under l labels inside the sequence, with the operand stack st at the br;
   RTrap: its redex is trap in a context other than [_], so it reduces to trap (E[trap] -> trap);
   RFinal: it is a result already, values or a lone trap;
   RStuck: no rule applies (validation rules it out). *)
Datatype: red = RStep ('h cfg) (instr list) | RBreak num (value list) | RTrap | RFinal | RStuck
End

Definition is_val_def:
  is_val (Const _) = T /\ is_val _ = F
End

Definition un_const_def:
  un_const (Const v) = v /\ un_const _ = I32 0w
End

(* vs holds the values to the left, top first. The redex is the first instruction that is not a value. *)
Definition red_def:
  red (imports : functype list) (hf : 'h hostfn) (c : 'h cfg) (vs : value list) ([] : instr list) = RFinal /\
  red imports hf c vs (Const v :: es) = red imports hf c (v :: vs) es /\
  (* E[trap] -> trap, when E is not [_]: here, when there are values to its left or instructions to its right *)
  red imports hf c vs (Trap :: es) = (if vs = [] /\ es = [] then RFinal else RTrap) /\
  red imports hf c vs (Label n k body :: es) =
    (if EVERY is_val body then
       (* label_n{instr*} val* end -> val* *)
       RStep c (MAP Const (REVERSE vs) ++ body ++ es)
     else
       case red imports hf c [] body of
       (* E[instr*] -> E[instr'*], with E = val* label_n{k} [_] end instr* *)
       | RStep c' body' => RStep c' (MAP Const (REVERSE vs) ++ Label n k body' :: es)
       (* label_n{instr*} B^0[val^n (br 0)] end -> val^n instr* *)
       | RBreak 0 st =>
           if n <= LENGTH st then RStep c (MAP Const (REVERSE vs) ++ MAP Const (REVERSE (TAKE n st)) ++ k ++ es) else RStuck
       (* a br l+1 inside is a br l at this level: B^(l+1) = val* label_n{k} B^l end instr* *)
       | RBreak (SUC l) st => RBreak l st
       (* E[trap] -> trap, E = val* label_n{k} E' end instr* *)
       | RTrap => RTrap
       | RFinal => RTrap
       | RStuck => RStuck) /\
  red imports hf c vs (e :: es) =
    case step_instr imports hf c e vs of
    | Go c' st is => RStep c' (MAP Const (REVERSE st) ++ is ++ es)
    | GoBr l => RBreak l vs
    | GoStuck => RStuck
End

(* S; F; instr* -> S'; F'; instr'*, for the one frame. NONE: finished (values, or trap), or stuck. *)
Definition wstep_def:
  wstep imports (hf : 'h hostfn) ((c : 'h cfg), es) =
    case red imports hf c [] es of
    | RStep c' es' => SOME (c', es')
    | RTrap => SOME (c, [Trap])
    | _ => NONE
End

Definition wnext_def:
  wnext imports hf x y <=> wstep imports hf x = SOME y
End

(* ---- Invocation (instructions.rst, "Function Calls") ---- *)

(* default_t = t.const 0 *)
Definition default_val_def:
  default_val T_i32 = I32 0w /\ default_val T_i64 = I64 0w
End

(* val^n (invoke a) -> frame_m{F} label_m{} instr* end end, F.locals = val^n (default_t)^k. The frame is the configuration's. *)
Definition invoke_def:
  invoke (f : func) (args : value list) (m : word8 list) (h : 'h) =
    (<| locals := args ++ MAP default_val f.flocals ; mem := m ; host := h |> : 'h cfg,
     [Label (LENGTH f.ftype.results) [] f.fbody])
End
