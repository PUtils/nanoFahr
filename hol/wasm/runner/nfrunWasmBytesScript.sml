(* The runner's module as the bytes of a .wasm file, for a memory of p pages of 64 KiB, and that they decode to it: nfrun_wasm_decodes.
   The bytes are written by the ML below, which nothing rests on: the theorem is about the bytes it wrote. p is in them in two places, the
   memory's size and the address TopAddr was compiled to, each a fixed number of bytes long, so one file serves for every size with those
   bytes changed. nfrun.wasm is the file for one page, and nfrun_wasm.h says where they are. *)
Theory nfrunWasmBytes
Ancestors
  wasmLang wasmSem wasm_sem_common wasmDecode panToWasmModule nfrunWasmCode list rich_list words mlstring
Libs
  preamble wordsLib

(* ---- The bytes that depend on p ---- *)

(* p in three bytes of unsigned LEB128. *)
Definition page_byte0_def[nocompute]: page_byte0 (p:word16) = n2w (128 + w2n p MOD 128) : word8
End
Definition page_byte1_def[nocompute]: page_byte1 (p:word16) = n2w (128 + (w2n p DIV 128) MOD 128) : word8
End
Definition page_byte2_def[nocompute]: page_byte2 (p:word16) = n2w (w2n p DIV 16384) : word8
End

(* 65536 * p in five bytes of signed LEB128, the first two of which are always 128. *)
Definition top_byte2_def[nocompute]: top_byte2 (p:word16) = n2w (128 + (4 * w2n p) MOD 128) : word8
End
Definition top_byte3_def[nocompute]: top_byte3 (p:word16) = n2w (128 + (w2n p DIV 32) MOD 128) : word8
End
Definition top_byte4_def[nocompute]: top_byte4 (p:word16) = n2w (w2n p DIV 4096) : word8
End

Theorem w2n_16[local]:
  w2n (p:word16) < 65536
Proof
  assume_tac (INST_TYPE [alpha |-> “:16”] w2n_lt) \\ fs []
QED

(* The proofs below keep DIV and MOD by constants away from the arithmetic decision procedures, which blow up on them: every step is
   linear in plain variables or an instance of a lemma. *)
Theorem w8_hi[local]:
  ∀x. x < 128 ⇒ w2n (n2w (128 + x) : word8) = 128 + x
Proof
  rpt strip_tac \\ REWRITE_TAC [w2n_n2w, EVAL “dimword (:8)”] \\ MATCH_MP_TAC LESS_MOD \\ decide_tac
QED

Theorem w8_lo[local]:
  ∀x. x < 128 ⇒ w2n (n2w x : word8) = x
Proof
  rpt strip_tac \\ REWRITE_TAC [w2n_n2w, EVAL “dimword (:8)”] \\ MATCH_MP_TAC LESS_MOD \\ decide_tac
QED

Theorem dec_u_three[local]:
  ∀x0 x1 x2 r a c d. w2n x0 = 128 + a ∧ a < 128 ∧ w2n x1 = 128 + c ∧ c < 128 ∧ w2n x2 = d ∧ d < 128 ⇒
    dec_u 5 ((x0:word8)::x1::x2::r) = SOME (a + 128 * (c + 128 * d), r)
Proof
  rpt strip_tac \\ simp [dec_u_def |> CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV]
QED

Theorem dec_s_five[local]:
  ∀x0 x1 x2 x3 x4 r a c d. w2n x0 = 128 ∧ w2n x1 = 128 ∧ w2n x2 = 128 + a ∧ a < 128 ∧ w2n x3 = 128 + c ∧ c < 128 ∧
    w2n x4 = d ∧ d < 64 ⇒
    dec_s 10 ((x0:word8)::x1::x2::x3::x4::r) = SOME (128 * (128 * (a + 128 * (c + 128 * d))), r)
Proof
  rpt strip_tac \\ simp [dec_s_def |> CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV]
QED

Theorem mod4[local]:
  ∀n q a. n = q * 32 + a ∧ a < 32 ⇒ (4 * n) MOD 128 = 4 * a ∧ 4 * a < 128
Proof
  rpt gen_tac \\ strip_tac \\ conj_tac \\ TRY decide_tac \\ MATCH_MP_TAC MOD_UNIQUE \\ qexists_tac ‘q’ \\ decide_tac
QED

local
  val div128 = MP (Q.SPEC ‘128’ DIVISION) (DECIDE “0n < 128”)
  val div32 = MP (Q.SPEC ‘32’ DIVISION) (DECIDE “0n < 32”)
  val dd128 = MP (Q.SPECL [‘128’, ‘128’] DIV_DIV_DIV_MULT) (DECIDE “0n < 128 ∧ 0n < 128”) |> REWRITE_RULE [EVAL “128n * 128”]
  val dd32 = MP (Q.SPECL [‘32’, ‘128’] DIV_DIV_DIV_MULT) (DECIDE “0n < 32 ∧ 0n < 128”) |> REWRITE_RULE [EVAL “32n * 128”]
  val digits128 = DECIDE “∀(n:num) m a c d. n = m * 128 + a ∧ m = d * 128 + c ⇒ n = a + 128 * (c + 128 * d)”
  val digits32 = DECIDE “∀(n:num) m a c d. n = m * 32 + a ∧ m = d * 128 + c ⇒ n = a + 32 * (c + 128 * d)”
  val n16 = “w2n (p:word16)”
  fun lt_from a b t = MP (Q.SPEC t (DECIDE “∀x:num. x < ^a ⇒ x < ^b”))
in
val dec_pages_thm = let
  val e1 = SPEC n16 div128
  val e2 = SPEC “^n16 DIV 128” div128 |> REWRITE_RULE [dd128]
  val dig = MATCH_MP digits128 (CONJ (CONJUNCT1 e1) (CONJUNCT1 e2))
  val m3 = prove (“^n16 DIV 16384 < 4”, REWRITE_TAC [MATCH_MP DIV_LT_X (DECIDE “0n < 16384”)] \\ assume_tac w2n_16 \\ decide_tac)
  val m3' = lt_from “4n” “128n” ‘^n16 DIV 16384’ m3
  val b0 = prove (“w2n (page_byte0 p) = 128 + ^n16 MOD 128”,
                  REWRITE_TAC [page_byte0_def] \\ MATCH_MP_TAC w8_hi \\ ACCEPT_TAC (CONJUNCT2 e1))
  val b1 = prove (“w2n (page_byte1 p) = 128 + (^n16 DIV 128) MOD 128”,
                  REWRITE_TAC [page_byte1_def] \\ MATCH_MP_TAC w8_hi \\ ACCEPT_TAC (CONJUNCT2 e2))
  val b2 = prove (“w2n (page_byte2 p) = ^n16 DIV 16384”, REWRITE_TAC [page_byte2_def] \\ MATCH_MP_TAC w8_lo \\ ACCEPT_TAC m3')
  val th = MATCH_MP dec_u_three (LIST_CONJ [b0, CONJUNCT2 e1, b1, CONJUNCT2 e2, b2, m3']) |> REWRITE_RULE [GSYM dig]
  val big = prove (“^n16 < 4294967296”, assume_tac w2n_16 \\ decide_tac)
in prove (“dec_u32 (page_byte0 p :: page_byte1 p :: page_byte2 p :: r) = SOME (w2n p, r)”,
  REWRITE_TAC [dec_u32_def, th] \\ simp_tac (srw_ss()) [big])
end
val dec_top_thm = let
  val e1 = SPEC n16 div32
  val e2 = SPEC “^n16 DIV 32” div128 |> REWRITE_RULE [dd32]
  val dig = MATCH_MP digits32 (CONJ (CONJUNCT1 e1) (CONJUNCT1 e2))
  val md = MATCH_MP mod4 (CONJ (CONJUNCT1 e1) (CONJUNCT2 e1))
  val m3 = prove (“^n16 DIV 4096 < 16”, REWRITE_TAC [MATCH_MP DIV_LT_X (DECIDE “0n < 4096”)] \\ assume_tac w2n_16 \\ decide_tac)
  val b2 = prove (“w2n (top_byte2 p) = 128 + 4 * (^n16 MOD 32)”,
                  REWRITE_TAC [top_byte2_def, CONJUNCT1 md] \\ MATCH_MP_TAC w8_hi \\ ACCEPT_TAC (CONJUNCT2 md))
  val b3 = prove (“w2n (top_byte3 p) = 128 + (^n16 DIV 32) MOD 128”,
                  REWRITE_TAC [top_byte3_def] \\ MATCH_MP_TAC w8_hi \\ ACCEPT_TAC (CONJUNCT2 e2))
  val b4 = prove (“w2n (top_byte4 p) = ^n16 DIV 4096”,
                  REWRITE_TAC [top_byte4_def] \\ MATCH_MP_TAC w8_lo \\ ACCEPT_TAC (lt_from “16n” “128n” ‘^n16 DIV 4096’ m3))
  val w128 = EVAL “w2n (128w : word8)”
  val th = MATCH_MP dec_s_five
             (LIST_CONJ [w128, w128, b2, CONJUNCT2 md, b3, CONJUNCT2 e2, b4, lt_from “16n” “64n” ‘^n16 DIV 4096’ m3])
  val scale = MATCH_MP (DECIDE “∀(n:num) a c d. n = a + 32 * (c + 128 * d) ⇒
                                  128 * (128 * (4 * a + 128 * (c + 128 * d))) = 65536 * n”) dig
in prove (“dec_s64 (128w :: 128w :: top_byte2 p :: top_byte3 p :: top_byte4 p :: r) = SOME (n2w (65536 * w2n p), r)”,
  REWRITE_TAC [dec_s64_def, th, scale] \\ simp_tac (srw_ss()) [])
end
end

Theorem dec_pages = dec_pages_thm;
Theorem dec_top = dec_top_thm;

(* ---- Writing the bytes ---- *)

datatype part = B of int | T of term;

fun uleb n = if n < 128 then [B n] else B (128 + n mod 128) :: uleb (n div 128);
fun sleb (n : IntInf.int) =
  let val b = IntInf.toInt (n mod 128) val m = n div 128
  in if (m = 0 andalso b < 64) orelse (m = ~1 andalso b >= 64) then [B b] else B (b + 128) :: sleb m end;
fun str s = uleb (size s) @ map (B o Char.ord) (String.explode s);
fun vec xs = uleb (length xs) @ List.concat xs;
fun section id body = B id :: uleb (length body) @ body;
val byte_term = fn B n => wordsSyntax.mk_wordii (n, 8) | T t => t;
fun bytes ps = listSyntax.mk_list (map byte_term ps, “:word8”);

val p = “p : word16”;
val nb = “65536 * w2n ^p”;
val num = Arbnum.toInt o wordsSyntax.dest_word_literal;
fun alist th = map pairSyntax.dest_pair (fst (listSyntax.dest_list (rhs (concl th))));
val plain = map (fn (a, b) => (b, num a)) (alist plain_ops_def);
val indexed = map (fn (a, b) => (b, num a)) (alist index_ops_def);
val memory = map (fn (a, b) => (b, num a)) (alist memory_ops_def);
(* The number of the entry whose function, at the arguments xs, is t. *)
fun entry table xs t =
  let fun at f = rhs (concl (QCONV (DEPTH_CONV BETA_CONV) (list_mk_comb (f, xs))))
  in case List.find (fn (f, _) => aconv (at f) t) table of
       SOME (_, b) => B b
     | NONE => raise Fail ("not in the table: " ^ term_to_string t) end;

fun instr t =
  let val (c, args) = strip_comb t val n = fst (dest_const c)
  in case (n, args) of
       ("Block", [_, is]) => [B 0x02, B 0x40] @ instrs is @ [B 0x0B]
     | ("Loop", [_, is]) => [B 0x03, B 0x40] @ instrs is @ [B 0x0B]
     | ("If", [_, is1, is2]) =>
         [B 0x04, B 0x40] @ instrs is1 @ (if listSyntax.is_nil is2 then [] else B 0x05 :: instrs is2) @ [B 0x0B]
     | _ =>
     case List.find (fn (i, _) => aconv i t) plain of
       SOME (_, b) => [B b]
     | NONE =>
     if n = "Numeric" then
       let val w = rand (hd args)
       in B 0x42 ::
          (if wordsSyntax.is_word_literal w then
             let val v = Arbnum.toLargeInt (wordsSyntax.dest_word_literal w)
             in sleb (if v >= IntInf.pow (2, 63) then v - IntInf.pow (2, 64) else v) end
           else if aconv w “n2w ^nb : word64” then
             [B 128, B 128, T “top_byte2 ^p”, T “top_byte3 ^p”, T “top_byte4 ^p”]
           else raise Fail ("a constant that is no number: " ^ term_to_string w)) end
     else if n = "MemRead" orelse n = "MemWrite" then
       let val (_, xs) = strip_comb (hd args) val a = List.last xs val ofs = List.nth (xs, length xs - 2)
       in entry memory [ofs, a] t :: uleb (num a) @ uleb (num ofs) end
     else
       let val i = rand (if n = "Variable" then hd args else t)
       in entry indexed [i] t :: uleb (num i) end
  end
and instrs is = List.concat (map instr (fst (listSyntax.dest_list is)));

(* The functions, each with its type, and its locals and body as evaluated. *)
val funcs = fst (listSyntax.dest_list (rhs (concl (SPEC nb nfrun_wasm_def))));
val wasm_defs = List.mapPartial (fn (n, th) => if String.isSuffix "_wasm_def" n andalso n <> "nfrun_wasm_def" then SOME th else NONE)
                                (DB.definitions "nfrunWasmCode");
val field = REWRITE_CONV wasm_defs THENC EVAL;
fun fields f = (field “(^f).ftype”, field “(^f).locals”, field “(^f).body”);
val fielded = map (fn f => (f, fields f)) funcs;

fun code (_, (_, ls, is)) =
  let val n = length (fst (listSyntax.dest_list (rhs (concl ls))))
      val body = (if n = 0 then [B 0] else [B 1] @ uleb n @ [B 0x7E]) @ instrs (rhs (concl is)) @ [B 0x0B]
  in uleb (length body) @ body end;
val codes = map code fielded;

fun define_bytes name ps =
  let val ds = List.exists (fn T _ => true | _ => false) ps
      val v = if ds then mk_comb (mk_var (name, “:word16 -> word8 list”), p) else mk_var (name, “:word8 list”)
      val th = new_definition (name ^ "_def", mk_eq (v, bytes ps))
  in (lhs (concl (SPEC_ALL th)), th) end;

val names = map (fn f => let val n = fst (dest_const (rator f)) in String.substring (n, 0, size n - 5) ^ "_bytes" end) funcs;
val code_defs = ListPair.mapEq (fn (n, ps) => define_bytes n ps) (names, codes);

val types = map (fn (a, b) => (fst (listSyntax.dest_list a), fst (listSyntax.dest_list b)))
                (map pairSyntax.dest_pair (fst (listSyntax.dest_list (rhs (concl (EVAL “nfrun_types”))))));
fun valtype t = [B (if aconv t “Tnum Int W64” then 0x7E else 0x7F)];
val imports = map (fn s => stringSyntax.fromHOLstring (rhs (concl (EVAL “explode ^s”))))
                  (fst (listSyntax.dest_list (rhs (concl nfrun_imports_def))));
val pages = [T “page_byte0 ^p”, T “page_byte1 ^p”, T “page_byte2 ^p”];
val parts =
  [("header", map B [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]),
   ("type_section", section 1 (vec (map (fn (a, b) => B 0x60 :: vec (map valtype a) @ vec (map valtype b)) types))),
   ("import_section", section 2 (vec (map (fn s => str "nf" @ str s @ [B 0] @ uleb (length types - 1)) imports))),
   ("function_section", section 3 (vec (map (fn (_, (t, _, _)) => uleb (num (rhs (concl t)))) fielded))),
   ("memory_section", section 5 (vec [B 1 :: pages @ pages])),
   ("export_section", section 7 (vec [str "main" @ [B 0] @ uleb (length imports + 4), str "memory" @ [B 2, B 0]])),
   ("code_head", B 10 :: uleb (length (vec codes))),
   ("code_count", uleb (length codes))];
val part_defs = map (fn (n, ps) => define_bytes n ps) parts;
fun part n = fst (valOf (List.find (fn (t, _) => fst (dest_const (fst (strip_comb t))) = n) part_defs));
val all_code = listSyntax.mk_list (map fst code_defs, “:word8 list”);

Definition nfrun_wasm_bytes_def:
  nfrun_wasm_bytes ^p =
    ^(part "header") ++ ^(part "type_section") ++ ^(part "import_section") ++ ^(part "function_section") ++
    ^(part "memory_section") ++ ^(part "export_section") ++ ^(part "code_head") ++ ^(part "code_count") ++ FLAT ^all_code
End

(* ---- What they decode to ---- *)

val _ = List.app (fn t => computeLib.temp_set_EVAL_skip t (SOME 1)) [“option_CASE”, “list_CASE”];
(* Tried before the definitions, as added after them. *)
val () = computeLib.add_funs [dec_top, dec_pages];

(* Each function's bytes decode to its locals and body, whatever follows. *)
fun code_decodes ((f, (_, ls, is)), (b, def)) =
  let val th = (REWRITE_CONV [def] THENC EVAL) “dec_code (^b ++ r)”
      val want = “SOME (((^f).locals, (^f).body), r : word8 list)”
      val th1 = TRANS th (SYM (REWRITE_CONV [ls, is] want))
      val _ = print ("decoded " ^ fst (dest_const (fst (strip_comb b))) ^ "\n")
  in GEN “r : word8 list” th1 end;
val code_thms = ListPair.mapEq code_decodes (fielded, code_defs);

Theorem dec_times_flat[local]:
  ∀xs bss. LIST_REL (λx b. ∀r. d (b ++ r) = SOME (x, r)) xs bss ⇒ dec_times d (LENGTH xs) (FLAT bss) = SOME (xs, [])
Proof
  Induct \\ simp [PULL_EXISTS, dec_times_def]
QED

val code_values = listSyntax.mk_list (map (fn f => “((^f).locals, (^f).body)”) funcs, “:valtype list # instr list”);

Theorem code_lengths[local] =
  LIST_CONJ (map (fn (b, def) => (REWRITE_CONV [def] THENC EVAL) “LENGTH ^b”) (code_defs @ part_defs));

Theorem code_section_decodes:
  dec_section 10w (dec_vec dec_code) (^(part "code_head") ++ ^(part "code_count") ++ FLAT ^all_code ++ r) = SOME (^code_values, r)
Proof
  ‘dec_times dec_code (LENGTH ^code_values) (FLAT ^all_code) = SOME (^code_values, [])’ by
    (irule dec_times_flat \\ rewrite_tac [LIST_REL_def] \\ BETA_TAC \\ rewrite_tac code_thms)
  \\ ‘dec_vec dec_code (^(part "code_count") ++ FLAT ^all_code) = SOME (^code_values, [])’ by
    (pop_assum mp_tac \\ rewrite_tac [dec_vec_def, LENGTH]
     \\ qabbrev_tac ‘cs = FLAT ^all_code’ \\ qabbrev_tac ‘vs = ^code_values’
     \\ rewrite_tac (map snd part_defs) \\ simp [dec_u32_def, dec_u_def |> CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV])
  \\ ‘LENGTH (^(part "code_count") ++ FLAT ^all_code) = ^(numSyntax.term_of_int (length (vec codes)))’ by
    (rewrite_tac [LENGTH_APPEND, LENGTH_FLAT, MAP, SUM, code_lengths] \\ EVAL_TAC)
  \\ qabbrev_tac ‘cs = ^(part "code_count") ++ FLAT ^all_code’
  \\ ‘^(part "code_head") ++ ^(part "code_count") ++ FLAT ^all_code ++ r = ^(part "code_head") ++ (cs ++ r)’ by
    simp [Abbr ‘cs’]
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ qpat_x_assum ‘Abbrev _’ kall_tac
  \\ qabbrev_tac ‘vs = ^code_values’
  \\ qpat_x_assum ‘dec_times _ _ _ = _’ kall_tac
  \\ ‘split_at (LENGTH cs) (cs ++ r) = SOME (cs, r)’ by simp [split_at_append]
  \\ pop_assum mp_tac \\ asm_rewrite_tac [] \\ strip_tac
  \\ rewrite_tac (map snd part_defs)
  \\ simp [dec_section_def, dec_u32_def, dec_u_def |> CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV]
QED

fun sec_thm n id d = (REWRITE_CONV (map snd part_defs) THENC EVAL) “dec_section ^(wordsSyntax.mk_wordii (id, 8)) (dec_vec ^d) (^(part n) ++ r)”;
Theorem types_decode = sec_thm "type_section" 1 “dec_functype”;
Theorem imports_decode = sec_thm "import_section" 2 “dec_import”;
Theorem functions_decode = sec_thm "function_section" 3 “dec_index”;
Theorem memory_decodes = sec_thm "memory_section" 5 “dec_memory”;
Theorem exports_decode = sec_thm "export_section" 7 “dec_export”;
val _ = print (term_to_string (concl memory_decodes) ^ "\n" ^ term_to_string (concl exports_decode) ^ "\n");

(* The module's functions again, from the parts of them the sections hold. *)
Theorem func_parts[local]:
  (f : func).ftype = t ⇒ <| ftype := t; locals := f.locals; body := f.body |> = f
Proof
  rw [func_component_equality]
QED

val func_thms = map (fn (f, (t, _, _)) => MATCH_MP func_parts t) fielded;

(* The bytes, with any custom sections after them, are the runner's module with p pages of memory. *)
Theorem nfrun_wasm_decodes:
  all_custom (LENGTH extra) extra ⇒
  dec_module (nfrun_wasm_bytes ^p ++ extra) =
    SOME <| m_types := nfrun_types; m_imports := nfrun_imports; m_funcs := nfrun_wasm ^nb; m_pages := w2n ^p;
            m_exports := [(«main», 0, 10); («memory», 2, 0)] |>
Proof
  strip_tac \\ rewrite_tac [nfrun_wasm_bytes_def, GSYM APPEND_ASSOC, dec_module_def]
  \\ ‘∀r. split_at 8 (^(part "header") ++ r) = SOME (^(part "header"), r)’ by
       (rewrite_tac (map snd part_defs) \\ EVAL_TAC \\ simp [])
  \\ pop_assum (fn th => rewrite_tac [th]) \\ rewrite_tac [optionTheory.option_case_def, pairTheory.pair_case_thm] \\ BETA_TAC
  \\ ‘^(part "header") = [0x00w; 0x61w; 0x73w; 0x6Dw; 0x01w; 0x00w; 0x00w; 0x00w]’ by rewrite_tac (map snd part_defs)
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ ntac 18 (rewrite_tac [types_decode, imports_decode, functions_decode, memory_decodes, exports_decode,
                            REWRITE_RULE [GSYM APPEND_ASSOC] code_section_decodes, optionTheory.option_case_def, pairTheory.pair_case_thm]
              \\ BETA_TAC)
  \\ ‘nfrun_types = ^(rhs (concl (EVAL “nfrun_types”)))’ by EVAL_TAC
  \\ asm_rewrite_tac [] \\ simp [nfrun_imports_def, nfrun_wasm_def, host_type_def, oEL_def]
  \\ rewrite_tac func_thms \\ EVAL_TAC
QED

(* ---- The file ---- *)

local
  val file = List.concat (map snd parts) @ List.concat codes
  fun at x = valOf (Option.map #1 (List.find (fn (_, T t) => aconv t x | _ => false) (ListPair.zip (List.tabulate (length file, I), file))))
  fun value (B n) = n | value (T t) = num (rhs (concl (REWRITE_CONV [page_byte0_def, page_byte1_def, page_byte2_def, top_byte2_def,
                                                top_byte3_def, top_byte4_def, ASSUME “p = 1w : word16”] t) |> EVAL |> concl |> rhs))
  val f = BinIO.openOut "nfrun.wasm"
  val _ = BinIO.output (f, Word8Vector.fromList (map (Word8.fromInt o value) file))
  val _ = BinIO.closeOut f
  val h = TextIO.openOut "nfrun_wasm.h"
  val p0 = at “page_byte0 ^p” val t2 = at “top_byte2 ^p”
  val _ = TextIO.output (h,
    "/* Where a memory of p pages of 64 KiB is in nfrun.wasm: p twice, at each of the first two, in three bytes of unsigned LEB128, and\n" ^
    "   65536 * p at the third, in five bytes of signed LEB128. Written by nfrunWasmBytesScript.sml, whose theorem is about every p. */\n" ^
    "#define NFRUN_WASM_PAGES_AT " ^ Int.toString p0 ^ "\n#define NFRUN_WASM_MOST_PAGES_AT " ^ Int.toString (p0 + 3) ^
    "\n#define NFRUN_WASM_TOP_AT " ^ Int.toString (t2 - 2) ^ "\n")
  val _ = TextIO.closeOut h
in
  val _ = print ("nfrun.wasm: " ^ Int.toString (length file) ^ " bytes\n")
end;
