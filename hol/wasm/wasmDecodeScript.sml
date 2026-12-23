(* The WebAssembly binary format, as a decoder: dec_module gives the module that a file's bytes are. It reads the part of the format that
   the runner's module uses, section by section in the specification's order: function types, imported functions, functions, one memory
   of a fixed size, exports and code, then custom sections, which it skips. Anything else is NONE. It may take a file that a browser
   refuses, such as one that does not validate, and that file does not run. module_start is the state such a module starts in. *)
Theory wasmDecode
Ancestors
  wasmLang wasmSem wasm_sem_common words list rich_list mlstring alist
Libs
  preamble wordsLib

(* ---- Numbers: LEB128 ---- *)

(* An unsigned number in at most n bytes, seven bits each, lowest first; the top bit says that more follow. *)
Definition dec_u_def:
  (dec_u 0 (bs : word8 list) = NONE) ∧
  (dec_u (SUC n) [] = NONE) ∧
  (dec_u (SUC n) (b::bs) =
     if w2n b < 128 then SOME (w2n b, bs)
     else case dec_u n bs of
          | NONE => NONE
          | SOME (v, r) => SOME (w2n b - 128 + 128 * v, r))
End

Definition dec_u32_def:
  dec_u32 bs = case dec_u 5 bs of
               | NONE => NONE
               | SOME (v, r) => if v < 4294967296 then SOME (v, r) else NONE
End

(* A signed number, modulo 2 ** 64: in the last byte, bit 6 is the sign. *)
Definition dec_s_def:
  (dec_s 0 (bs : word8 list) = NONE) ∧
  (dec_s (SUC n) [] = NONE) ∧
  (dec_s (SUC n) (b::bs) =
     if w2n b < 64 then SOME (w2n b, bs)
     else if w2n b < 128 then SOME (18446744073709551488 + w2n b, bs)
     else case dec_s n bs of
          | NONE => NONE
          | SOME (v, r) => SOME (w2n b - 128 + 128 * v, r))
End

Definition dec_s64_def:
  dec_s64 bs = case dec_s 10 bs of
               | NONE => NONE
               | SOME (v, r) => SOME (n2w v : word64, r)
End

(* ---- Vectors, names and sections ---- *)

Definition split_at_def:
  (split_at 0 bs = SOME ([], bs)) ∧
  (split_at (SUC n) [] = NONE) ∧
  (split_at (SUC n) (b::bs) = case split_at n bs of
                              | NONE => NONE
                              | SOME (xs, r) => SOME (b::xs, r))
End

Definition dec_times_def:
  (dec_times d 0 bs = SOME ([], bs)) ∧
  (dec_times d (SUC n) bs =
     case d bs of
     | NONE => NONE
     | SOME (x, r) => case dec_times d n r of
                      | NONE => NONE
                      | SOME (xs, r') => SOME (x::xs, r'))
End

Definition dec_vec_def:
  dec_vec d bs = case dec_u32 bs of
                 | NONE => NONE
                 | SOME (n, r) => dec_times d n r
End

Definition dec_name_def:
  dec_name bs = case dec_u32 bs of
                | NONE => NONE
                | SOME (n, r) => case split_at n r of
                                 | NONE => NONE
                                 | SOME (cs, r') => SOME (implode (MAP (CHR o w2n) cs), r')
End

(* A section: its number, its size, and contents that d reads all of. *)
Definition dec_section_def:
  dec_section id d bs =
    case bs of
    | [] => NONE
    | b::r =>
      if b ≠ id then NONE else
      case dec_u32 r of
      | NONE => NONE
      | SOME (n, r1) =>
        case split_at n r1 of
        | NONE => NONE
        | SOME (cs, r2) => case d cs of
                           | SOME (x, []) => SOME (x, r2)
                           | _ => NONE
End

(* ---- Types ---- *)

Definition dec_valtype_def:
  (dec_valtype [] = NONE) ∧
  (dec_valtype ((b:word8)::bs) = if b = 0x7Fw then SOME (Tnum Int W32, bs)
                                 else if b = 0x7Ew then SOME (Tnum Int W64, bs)
                                 else NONE)
End

Definition dec_functype_def:
  (dec_functype [] = NONE) ∧
  (dec_functype ((b:word8)::bs) =
     if b ≠ 0x60w then NONE else
     case dec_vec dec_valtype bs of
     | NONE => NONE
     | SOME (ps, r) => case dec_vec dec_valtype r of
                       | NONE => NONE
                       | SOME (rs, r') => SOME ((ps, rs) : functype, r'))
End

(* ---- Instructions ---- *)

Definition plain_ops_def:
  plain_ops : (word8 # instr) list =
    [(0x00w, Unreachable); (0x0Fw, Return); (0x1Aw, Parametric Drop);
     (0x45w, Numeric (N_eqz W32)); (0x50w, Numeric (N_eqz W64));
     (0x51w, Numeric (N_compare (Eq Int W64))); (0x52w, Numeric (N_compare (Ne Int W64)));
     (0x53w, Numeric (N_compare (Lt_ Signed W64))); (0x54w, Numeric (N_compare (Lt_ Unsigned W64)));
     (0x59w, Numeric (N_compare (Ge_ Signed W64))); (0x5Aw, Numeric (N_compare (Ge_ Unsigned W64)));
     (0x7Cw, Numeric (N_binary (Add Int W64))); (0x7Dw, Numeric (N_binary (Sub Int W64)));
     (0x7Ew, Numeric (N_binary (Mul Int W64))); (0x83w, Numeric (N_binary (And W64)));
     (0x84w, Numeric (N_binary (Or W64))); (0x85w, Numeric (N_binary (Xor W64)));
     (0x86w, Numeric (N_binary (Shl W64))); (0x87w, Numeric (N_binary (Shr_ Signed W64)));
     (0x88w, Numeric (N_binary (Shr_ Unsigned W64))); (0x8Aw, Numeric (N_binary (Rotr W64)));
     (0xA7w, Numeric (N_convert WrapI64)); (0xADw, Numeric (N_unary (ExtendI32_ Unsigned)))]
End

Definition index_ops_def:
  index_ops : (word8 # (word32 -> instr)) list =
    [(0x0Cw, Br); (0x0Dw, BrIf); (0x10w, Call); (0x20w, λi. Variable (LocalGet i)); (0x21w, λi. Variable (LocalSet i))]
End

(* The offset, then the alignment, as the instructions have them; the bytes have the alignment first. *)
Definition memory_ops_def:
  memory_ops : (word8 # (word32 -> word32 -> instr)) list =
    [(0x29w, λofs a. MemRead (Load Int W64 ofs a)); (0x31w, λofs a. MemRead (LoadNarrow I8x16 Unsigned W64 ofs a));
     (0x37w, λofs a. MemWrite (Store Int W64 ofs a)); (0x3Cw, λofs a. MemWrite (StoreNarrow I8x16 W64 ofs a))]
End

(* An instruction that holds no others, from its first byte. *)
Definition dec_simple_def:
  dec_simple (b:word8) bs =
    case ALOOKUP plain_ops b of
    | SOME i => SOME (i, bs)
    | NONE =>
    case ALOOKUP index_ops b of
    | SOME f => (case dec_u32 bs of
                 | NONE => NONE
                 | SOME (i, r) => SOME (f (n2w i), r))
    | NONE =>
    case ALOOKUP memory_ops b of
    | SOME f => (case dec_u32 bs of
                 | NONE => NONE
                 | SOME (a, r) => if 31 < a then NONE else
                                  case dec_u32 r of
                                  | NONE => NONE
                                  | SOME (ofs, r') => SOME (f (n2w ofs) (n2w a), r'))
    | NONE =>
    if b = 0x42w then case dec_s64 bs of
                      | NONE => NONE
                      | SOME (w, r) => SOME (Numeric (N_const64 Int w), r)
    else NONE
End

(* Instructions up to an end, 0x0B, or an else, 0x05, and which it was. 0x40 is a block's type when it leaves nothing. At most n deep and
   n long, for which a body's size in bytes is enough. *)
Definition dec_seq_def:
  (dec_seq 0 bs = NONE) ∧
  (dec_seq (SUC n) [] = NONE) ∧
  (dec_seq (SUC n) ((b:word8)::bs) =
     if b = 0x0Bw ∨ b = 0x05w then SOME ([], b, bs) else
     case (if b = 0x02w ∨ b = 0x03w then
             (case bs of
              | [] => NONE
              | t::r => if t ≠ 0x40w then NONE else
                        case dec_seq n r of
                        | NONE => NONE
                        | SOME (is, e, r1) => if e ≠ 0x0Bw then NONE
                                              else SOME (if b = 0x02w then Block BlkNil is else Loop BlkNil is, r1))
           else if b = 0x04w then
             (case bs of
              | [] => NONE
              | t::r => if t ≠ 0x40w then NONE else
                        case dec_seq n r of
                        | NONE => NONE
                        | SOME (is1, e, r1) => if e = 0x0Bw then SOME (If BlkNil is1 [], r1) else
                                               case dec_seq n r1 of
                                               | NONE => NONE
                                               | SOME (is2, e, r2) => if e ≠ 0x0Bw then NONE else SOME (If BlkNil is1 is2, r2))
           else dec_simple b bs) of
     | NONE => NONE
     | SOME (i, r) => case dec_seq n r of
                      | NONE => NONE
                      | SOME (is, e, r') => SOME (i::is, e, r'))
End

(* ---- Functions, imports, memory, exports ---- *)

Definition dec_index_def:
  dec_index = dec_u32
End

Definition dec_locals_def:
  dec_locals bs = case dec_u32 bs of
                  | NONE => NONE
                  | SOME (n, r) => case dec_valtype r of
                                   | NONE => NONE
                                   | SOME (t, r') => SOME (REPLICATE n t, r')
End

Definition dec_body_def:
  dec_body n bs = case dec_vec dec_locals bs of
                  | NONE => NONE
                  | SOME (ls, r) => case dec_seq n r of
                                    | SOME (is, e, []) => if e = 0x0Bw then SOME (FLAT ls, is) else NONE
                                    | _ => NONE
End

Definition dec_code_def:
  dec_code bs = case dec_u32 bs of
                | NONE => NONE
                | SOME (n, r) => case split_at n r of
                                 | NONE => NONE
                                 | SOME (cs, r') => case dec_body n cs of
                                                    | NONE => NONE
                                                    | SOME x => SOME (x, r')
End

(* An imported function: the module it is from, its name, its type. *)
Definition dec_import_def:
  dec_import bs = case dec_name bs of
                  | NONE => NONE
                  | SOME (m, r) =>
                    case dec_name r of
                    | NONE => NONE
                    | SOME (f, r1) =>
                      case r1 of
                      | [] => NONE
                      | b::r2 => if b ≠ 0w then NONE else
                                 case dec_u32 r2 of
                                 | NONE => NONE
                                 | SOME (t, r3) => SOME ((m, f, t), r3)
End

(* A memory with a least and a greatest size, in pages of 64 KiB. *)
Definition dec_memory_def:
  (dec_memory [] = NONE) ∧
  (dec_memory ((b:word8)::bs) = if b ≠ 1w then NONE else
                                case dec_u32 bs of
                                | NONE => NONE
                                | SOME (lo, r) => case dec_u32 r of
                                                  | NONE => NONE
                                                  | SOME (hi, r') => SOME ((lo, hi), r'))
End

(* What a name exports: a kind, 0 for a function and 2 for a memory, and a number. *)
Definition dec_export_def:
  dec_export bs = case dec_name bs of
                  | NONE => NONE
                  | SOME (x, r) => case r of
                                   | [] => NONE
                                   | k::r1 => case dec_u32 r1 of
                                              | NONE => NONE
                                              | SOME (i, r2) => SOME ((x, w2n (k:word8), i), r2)
End

(* Custom sections only. *)
Definition all_custom_def:
  (all_custom 0 (bs : word8 list) ⇔ bs = []) ∧
  (all_custom (SUC n) bs ⇔ bs = [] ∨ ∃x r. dec_section 0w (λcs. SOME (cs, [] : word8 list)) bs = SOME (x, r) ∧ all_custom n r)
End

(* ---- The module ---- *)

Datatype:
  bin_module = <| m_types : functype list; m_imports : mlstring list; m_funcs : func list; m_pages : num;
                  m_exports : (mlstring # num # num) list |>
End

(* Every import is a host call of the runner's kind: two arrays, each a pointer and a length, and no result. *)
Definition host_type_def:
  host_type : functype = (REPLICATE 4 (Tnum Int W32), [])
End

Definition dec_module_def:
  dec_module bs =
    case split_at 8 bs of
    | NONE => NONE
    | SOME (h, bs) =>
    if h ≠ [0x00w; 0x61w; 0x73w; 0x6Dw; 0x01w; 0x00w; 0x00w; 0x00w] then NONE else
    case dec_section 1w (dec_vec dec_functype) bs of
    | NONE => NONE
    | SOME (types, bs) =>
    case dec_section 2w (dec_vec dec_import) bs of
    | NONE => NONE
    | SOME (imports, bs) =>
    case dec_section 3w (dec_vec dec_index) bs of
    | NONE => NONE
    | SOME (ftypes, bs) =>
    case dec_section 5w (dec_vec dec_memory) bs of
    | NONE => NONE
    | SOME (mems, bs) =>
    case dec_section 7w (dec_vec dec_export) bs of
    | NONE => NONE
    | SOME (exports, bs) =>
    case dec_section 10w (dec_vec dec_code) bs of
    | NONE => NONE
    | SOME (code, bs) =>
    if all_custom (LENGTH bs) bs ∧ EVERY (λ(m,f,t). m = «nf» ∧ oEL t types = SOME host_type) imports ∧
       LENGTH code = LENGTH ftypes ∧ LENGTH mems = 1 ∧ FST (HD mems) = SND (HD mems)
    then SOME <| m_types := types; m_imports := MAP (λ(m,f,t). f) imports;
                 m_funcs := MAP2 (λt (ls, is). <| ftype := n2w t; locals := ls; body := is |>) ftypes code;
                 m_pages := FST (HD mems); m_exports := exports |>
    else NONE
End

(* The state an instance of the module starts in: its memory is 0. *)
Definition module_start_def:
  module_start m ck (ffi : 'ffi ffi_state) =
    <| clock := ck; stack := []; locals := []; globals := []; memory := REPLICATE (65536 * m.m_pages) 0w; types := m.m_types;
       funcs := m.m_funcs; func_table := []; imports := m.m_imports; ffi := ffi |> : 'ffi wasmSem$state
End

(* ---- For proving what given bytes decode to ---- *)

Theorem split_at_append:
  ∀xs r. split_at (LENGTH xs) (xs ++ r) = SOME (xs, r)
Proof
  Induct \\ simp [split_at_def]
QED
