(* One pass of vm_step against one machine step. rep says the Pancake memory at the control block k holds the machine state s of program
   p; layout says the blocks it uses do not overlap. The theorem: from a state rep relates, vm_step ends in one rep relates to what step
   gives, for every instruction the VM implements. *)
Theory vmStep
Ancestors
  panSem panLang vmProg machine arith helpers calls funs
Libs
  preamble wordsLib blastLib

(* The status codes the control block holds; tests/harness.h prints the same numbers. *)
Definition stat_code_def:
  stat_code Running = 0w : word64 /\ stat_code (Halted v) = 1w /\ stat_code (Trapped BadPc) = 2w /\
  stat_code (Trapped Illegal) = 3w /\ stat_code (Trapped MemFault) = 4w /\ stat_code (Trapped DivZero) = 5w /\
  stat_code (Trapped BadCap) = 6w /\ stat_code OutOfFuel = 7w /\ stat_code (Trapped IoTooLarge) = 8w /\
  stat_code (Trapped HostFault) = 9w
End

(* Where the host calls' data is: the capability table's address and the capabilities it holds, and two scratch buffers. *)
Datatype: hblk =
  <| tb : word64 ; caps : word64 list ; sb : word64 ; ob : word64 |>
End

(* The control block's fifteen words, the sixteen registers, the code bytes, the instance's memory bytes, the capability table, and the
   scratch buffers, which must be readable but hold anything. The table holds exactly the granted capabilities: a capability number
   comes from a 32-bit immediate, so only those below 2 ** 32 matter. *)
Definition rep_def:
  rep k r m c h (M : word64 -> 64 word_lab) dm be p s <=>
    M k = Word (n2w s.pc) /\ M (k + 8w) = Word (n2w s.fuel) /\ M (k + 16w) = Word (stat_code s.stat) /\
    (!v. s.stat = Halted v ==> M (k + 24w) = Word v) /\ M (k + 32w) = Word r /\ M (k + 40w) = Word m /\
    M (k + 48w) = Word (n2w p.mem_size) /\ M (k + 56w) = Word c /\ M (k + 64w) = Word (n2w p.code_len) /\
    M (k + 72w) = Word p.modules /\
    (!i. i < 16 ==> M (r + (n2w i << 3)) = Word (s.regs i)) /\
    (!j. j < 8 * p.code_len ==> mem_load_byte M dm be (c + n2w j) = SOME (p.code_byte j)) /\
    (!j. j < p.mem_size ==> mem_load_byte M dm be (m + n2w j) = SOME (s.mem j)) /\
    s.pc < 2 ** 64 /\ s.fuel < 2 ** 64 /\
    M (k + 80w) = Word h.tb /\ M (k + 88w) = Word (n2w (LENGTH h.caps)) /\ M (k + 96w) = Word (n2w p.io_cap) /\
    M (k + 104w) = Word h.sb /\ M (k + 112w) = Word h.ob /\
    (!i. i < LENGTH h.caps ==> M (h.tb + (n2w i << 3)) = Word (EL i h.caps)) /\
    (!cap. cap < 2 ** 32 ==> (p.granted cap <=> MEM (n2w cap) h.caps)) /\
    (!j. j < 24 + p.io_cap ==> mem_load_byte M dm be (h.sb + n2w j) <> NONE) /\
    (!j. j < 16 + p.io_cap ==> mem_load_byte M dm be (h.ob + n2w j) <> NONE) /\
    LENGTH h.caps < 2 ** 64 /\ p.io_cap < 2 ** 32
End

(* Where things are, which does not change: every word the VM writes is addressable, and no byte the VM reads as code or memory shares
   a word with the control block or a register, nor a memory byte with a code byte. *)
Definition ctrl_def:
  ctrl (k : word64) = [k; k + 8w; k + 16w; k + 24w; k + 32w; k + 40w; k + 48w; k + 56w; k + 64w; k + 72w; k + 80w; k + 88w; k + 96w;
                       k + 104w; k + 112w]
End

Definition scratch_apart_def:
  scratch_apart k r m c h dm p a <=>
    ~MEM a (ctrl k) /\ (!i. i < 16 ==> a <> r + (n2w i << 3)) /\ (!i. i < LENGTH h.caps ==> a <> h.tb + (n2w i << 3)) /\
    (!j. j < 8 * p.code_len ==> a <> byte_align (c + n2w j)) /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j))
End

Definition layout_def:
  layout k r m c h dm p <=>
    EVERY (\a. a IN dm) (ctrl k) /\
    (!i. i < 16 ==> r + (n2w i << 3) IN dm /\ ~MEM (r + (n2w i << 3)) (ctrl k)) /\
    (!j. j < 8 * p.code_len ==> ~MEM (byte_align (c + n2w j)) (ctrl k) /\
                                (!i. i < 16 ==> byte_align (c + n2w j) <> r + (n2w i << 3))) /\
    (!j. j < p.mem_size ==> ~MEM (byte_align (m + n2w j)) (ctrl k) /\
                            (!i. i < 16 ==> byte_align (m + n2w j) <> r + (n2w i << 3)) /\
                            (!j'. j' < 8 * p.code_len ==> byte_align (m + n2w j) <> byte_align (c + n2w j'))) /\
    8 * p.code_len < 2 ** 64 /\ p.mem_size < 2 ** 64 /\
    (* The table is only read; every word the VM writes is elsewhere. *)
    (!i. i < LENGTH h.caps ==> h.tb + (n2w i << 3) IN dm /\ ~MEM (h.tb + (n2w i << 3)) (ctrl k) /\
                               (!j. j < 16 ==> h.tb + (n2w i << 3) <> r + (n2w j << 3)) /\
                               (!j. j < p.mem_size ==> byte_align (m + n2w j) <> h.tb + (n2w i << 3))) /\
    (* The scratch buffers share no word with anything else, nor with each other. *)
    (!j. j < 24 + p.io_cap ==> scratch_apart k r m c h dm p (byte_align (h.sb + n2w j)) /\
                               (!j'. j' < 16 + p.io_cap ==> byte_align (h.sb + n2w j) <> byte_align (h.ob + n2w j'))) /\
    (!j. j < 16 + p.io_cap ==> scratch_apart k r m c h dm p (byte_align (h.ob + n2w j))) /\
    (* The v128 module is outside these theorems: vm_step runs it, but nothing here says what it does. *)
    ~word_bit 2 p.modules
End

(* The words a step may write: the control block, the registers, the instance's memory and the scratch buffers. frame says a memory
   differs from another at most there, so an instance beside this one, whose words are elsewhere, is untouched. *)
Definition wr_def:
  wr k r m (h : hblk) p a <=> MEM a (ctrl k) \/ (?i. i < 16 /\ a = r + (n2w i << 3)) \/
    (?j. j < p.mem_size /\ a = byte_align (m + n2w j)) \/ (?j. j < 24 + p.io_cap /\ a = byte_align (h.sb + n2w j)) \/
    (?j. j < 16 + p.io_cap /\ a = byte_align (h.ob + n2w j))
End

Definition frame_def:
  frame k r m h p (M : word64 -> 'a word_lab) M0 <=> !a. ~wr k r m h p a ==> M a = M0 a
End

Theorem frame_refl[simp]:
  frame k r m h p M M
Proof
  simp[frame_def]
QED

Theorem frame_trans:
  frame k r m h p M2 M1 /\ frame k r m h p M1 M0 ==> frame k r m h p M2 M0
Proof
  simp[frame_def]
QED

(* What a word the step does not write is not, in the forms the evaluation leaves. *)
Theorem wr_facts:
  ~wr k r m h p a ==> ~MEM a (ctrl k) /\ a <> r /\ r <> a /\ (!i. i < 16 ==> a <> r + (n2w i << 3) /\ r + (n2w i << 3) <> a) /\
    (!j. j < p.mem_size ==> byte_align (m + n2w j) <> a) /\
    (!j. j < 24 + p.io_cap ==> byte_align (h.sb + n2w j) <> a) /\ (!j. j < 24 ==> byte_align (h.sb + n2w j) <> a) /\
    (!j. j < 16 + p.io_cap ==> byte_align (h.ob + n2w j) <> a) /\ (!j. j < 8 ==> byte_align (h.ob + n2w j) <> a)
Proof
  rw[wr_def] >> CCONTR_TAC >> gvs[] >>
  FIRST [qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `0` mp_tac) >> simp[] >> NO_TAC,
         qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. _ = byte_align (n2w j + h.sb) ==> _` (qspec_then `j` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. _ = byte_align (n2w j + h.ob) ==> _` (qspec_then `j` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. _ = byte_align (m + n2w j) ==> _` (qspec_then `j` mp_tac) >> fs[] >> NO_TAC]
QED

(* ---- The host, as the FFI oracle answers ---- *)

(* A word's eight bytes, low first, as store_le writes them. *)
Definition le8_def:
  le8 (v : word64) = GENLIST (byte_of v) 8
End

(* The machine's hosts are what the oracle answers to @host and @hostio, given exactly what the VM gives it: the capability, the words,
   the limit and the input bytes, and an output buffer of zeros, so the host sees nothing the machine does not show it. *)
Definition ffi_hosts_def:
  (ffi_hosts : 'ffi ffi_state hosts) =
    <| h_word := \cap x y st.
         case call_FFI st (ExtCall «host») (le8 (n2w cap) ++ le8 x ++ le8 y) (REPLICATE 8 0w) of
         | FFI_return st' bs => (load_le (\i. EL i bs) 0 8, st')
         | FFI_final _ => (0w, st) ;
       h_bytes := \cap x inb lim st.
         case call_FFI st (ExtCall «hostio») (le8 (n2w cap) ++ le8 x ++ le8 (n2w lim) ++ inb) (REPLICATE (16 + lim) 0w) of
         | FFI_return st' bs =>
             ((load_le (\i. EL i bs) 0 8, GENLIST (\i. EL (16 + i) bs) (w2n (load_le (\i. EL i bs) 8 8))), st')
         | FFI_final _ => ((0w, []), st) |>
End

(* The trust placed in the embedder: to @host and @hostio its oracle always answers, with as many bytes as it was given. One that ended
   the program instead would stop the VM with FinalFFI, which the machine has no counterpart for. Nothing else about the host is assumed. *)
Definition host_ok_def:
  host_ok (orc : 'ffi oracle) <=>
    !nm f conf bs. nm = «host» \/ nm = «hostio» ==>
      ?f' bs'. orc (ExtCall nm) f conf bs = Oracle_return f' bs' /\ LENGTH bs' = LENGTH bs
End

(* ---- Addresses ---- *)

Theorem shl3[local]:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem code_addr:
  c + (n2w p << 3) + n2w j = c + n2w (8 * p + j) : word64 /\ c + (n2w p << 3) = c + n2w (8 * p) : word64
Proof
  rewrite_tac[shl3, GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem data_addr:
  m + ea + n2w j = m + n2w (w2n ea + j) : word64
Proof
  Cases_on `ea` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> fs[]
QED

Theorem ctrl_mem[simp]:
  MEM a (ctrl k) <=> a = k \/ a = k + 8w \/ a = k + 16w \/ a = k + 24w \/ a = k + 32w \/ a = k + 40w \/ a = k + 48w \/
                     a = k + 56w \/ a = k + 64w \/ a = k + 72w \/ a = k + 80w \/ a = k + 88w \/ a = k + 96w \/
                     a = k + 104w \/ a = k + 112w
Proof
  simp[ctrl_def] >> metis_tac[]
QED

(* ---- What a store leaves alone ---- *)

Theorem mlb_upd:
  byte_align u <> a ==> mem_load_byte ((a =+ w) M) dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def, combinTheory.APPLY_UPDATE_THM]
QED

(* Storing a word anywhere never makes a readable byte unreadable: so the scratch buffers stay readable through every step, with no
   reasoning about where the store was. *)
Theorem readable_upd[simp]:
  mem_load_byte M dm be u <> NONE ==> mem_load_byte ((a =+ Word v) M) dm be u <> NONE
Proof
  rw[mem_load_byte_def, combinTheory.APPLY_UPDATE_THM] >> every_case_tac >> gvs[]
QED

Theorem st_byte_word:
  byte_align w <> x ==> st_byte M dm be w b x = M x
Proof
  rw[st_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM]
QED

Theorem stores_word:
  !n M k. (!i. i < n ==> byte_align (a + n2w (k + i)) <> x) ==> stores M dm be a v k n x = M x
Proof
  Induct >> rw[stores_def] >>
  `stores (st_byte M dm be (a + n2w k) (byte_of v k)) dm be a v (k + 1) n x = st_byte M dm be (a + n2w k) (byte_of v k) x`
    by (first_x_assum irule >> rw[] >> first_x_assum (qspec_then `SUC i` mp_tac) >> simp[ADD1]) >>
  simp[] >> irule st_byte_word >> first_x_assum (qspec_then `0` mp_tac) >> simp[]
QED

Theorem load_st[local]:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

(* The bytes a run of stores leaves: those it wrote, and what was there before everywhere else. *)
Theorem stores_load:
  !n M k u. k + n <= 8 /\ (!i. i < n ==> mem_load_byte M dm be (a + n2w (k + i)) <> NONE) ==>
    mem_load_byte (stores M dm be a v k n) dm be u =
      if ?i. i < n /\ u = a + n2w (k + i) then SOME (byte_of v (w2n (u - a))) else mem_load_byte M dm be u
Proof
  Induct >- rw[stores_def] >>
  (rpt strip_tac >> rewrite_tac[stores_def] >>
   `mem_load_byte M dm be (a + n2w k) <> NONE` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
   first_x_assum (qspecl_then [`st_byte M dm be (a + n2w k) (byte_of v k)`, `k + 1`, `u`] mp_tac) >>
   impl_tac >- (rw[] >> simp[load_st] >> rw[] >> first_x_assum (qspec_then `SUC i` mp_tac) >> simp[ADD1]) >>
   disch_then SUBST1_TAC >> simp[load_st]) >>
  (Cases_on `?i. i < n /\ u = a + n2w (i + (k + 1))` >> asm_rewrite_tac[]
   >- (`?j. j < SUC n /\ u = a + n2w (j + k)` by (fs[] >> qexists_tac `i + 1` >> simp[]) >> IF_CASES_TAC >> metis_tac[])
   >> Cases_on `u = a + n2w k` >> asm_rewrite_tac[]
   >- (IF_CASES_TAC >- (simp[] >> `k < dimword (:64)` by simp[] >> simp[]) >> fs[] >> first_x_assum (qspec_then `0` mp_tac) >> simp[])
   >> IF_CASES_TAC >> simp[] >> fs[] >> Cases_on `i` >> fs[] >> qpat_x_assum `!i. _ MOD _ = _ ==> _` (qspec_then `n'` mp_tac) >> simp[ADD1])
QED

Theorem readable_st_byte[local]:
  (mem_load_byte (st_byte M dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte M dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

(* Nor does a run of byte stores. *)
Theorem readable_stores[simp]:
  !n M k u. (mem_load_byte (stores M dm be a v k n) dm be u = NONE) <=> (mem_load_byte M dm be u = NONE)
Proof
  Induct >> rw[stores_def, readable_st_byte]
QED

(* ---- Evaluation: the same tactics as funsScript.sml ---- *)

(* evaluate_def without its While and DecCall clauses: loops are unfolded by hand, calls through the call lemmas. *)
val has_con = fn c => fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = c)) l end) handle _ => false;
val ev_core = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th)) (CONJUNCTS evaluate_def));
val run_ss = [ev_core, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
              lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def,
              DOMSUB_FUPDATE_THM, DOMSUB_FEMPTY, DOMSUB_FLOOKUP_THM];

Theorem flag[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

Theorem or01[local]:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) <> 0w <=> a \/ b
Proof
  rw[]
QED

(* A call: find the first DecCall in the goal, work out its arguments' values, instantiate the call lemma for that callee with them,
   prove the lemma's other hypotheses with simp, and rewrite. *)
fun is_dc t = (let val (f, args) = strip_comb t
                   val (c, _) = pairSyntax.dest_pair (hd args)
               in fst (dest_const f) = "evaluate" andalso fst (dest_const (fst (strip_comb c))) = "DecCall" end) handle _ => false;
fun inst_call asl extra tm lem =
  let val lem0 = SPEC_ALL lem
      val (hyp, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = INST s1 (INST_TYPE ty lem0)
      val gvs = free_varsl (tm :: asl)
      (* A variable the call does not determine, such as a word read from memory, is fixed by working out the left side of the
         hypothesis that names it. Several passes, since one such word can give the address of the next. *)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown h = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars (rhs h))
            fun try1 h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                         in fst (match_term (rhs h) v) end
            val cands = filter (fn h => is_eq h andalso unknown h) hs
        in case List.mapPartial (fn h => SOME (try1 h) handle _ => NONE) cands of
             [] => th
           | (sub :: _) => pass (INST sub th)
        end
  in pass lem1 end;
fun call_tac lems extra (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call asl extra tm) lems) (find_terms is_dc w)
  in (mp_tac th >> impl_tac >- simp (extra @ run_ss) >> disch_then strip_assume_tac >>
      pop_assum (fn th => once_rewrite_tac [th])) g end;

fun body_tac defs = simp (defs @ run_ss) >> rpt (IF_CASES_TAC >> simp (defs @ run_ss)) >> simp[flag];
fun run_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE call_tac lems defs ORELSE IF_CASES_TAC);


Theorem w2w8:
  !b:word8. (w2w b : word64) = n2w (w2n b)
Proof
  simp[w2w_def]
QED

Theorem b8:
  !b:word8. w2n b < 256
Proof
  gen_tac >> mp_tac (Q.ISPEC `b:word8` w2n_lt) >> simp[]
QED

Theorem addr_ne[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

Theorem and01[local]:
  ((if a then 1w else 0w) && (if b then 1w else 0w) : word64) = (if a /\ b then 1w else 0w)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem or01b[local]:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem stat_code_0:
  stat_code st = 0w <=> st = Running
Proof
  Cases_on `st` >> simp[stat_code_def] >> TRY (Cases_on `t`) >> simp[stat_code_def]
QED

val mem_ss = [mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, flag,
              and01, or01b];
val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_alu, call_alu_op, call_udiv, call_fits,
                 call_load_mem, call_store_le, call_goto];

(* ---- The machine side ---- *)

Theorem step_cost_1:
  step_cost p i = 1
Proof
  rw[step_cost_def] >> CASE_TAC >> simp[cost_def, opcode_cost_def]
QED

(* The immediate, as the VM assembles it from bytes 4 to 7: the same 32 bits, zero extended. *)
Theorem imm_word:
  ((n2w (w2n (b4:word8)) : word64) || n2w (w2n (b5:word8)) << 8 || n2w (w2n (b6:word8)) << 16 || n2w (w2n (b7:word8)) << 24) =
  w2w (imm_of_bytes b4 b5 b6 b7)
Proof
  `!b:word8. (n2w (w2n b) : word64) = w2w b` by simp[w2w_def] >> simp[] >>
  `imm_of_bytes b4 b5 b6 b7 = (w2w b4 : word32) || w2w b5 << 8 || w2w b6 << 16 || w2w b7 << 24` suffices_by
     (simp[] >> BBLAST_TAC) >>
  simp[imm_of_bytes_def] >>
  `((w2w b4 : word32) || w2w b5 << 8 || w2w b6 << 16 || w2w b7 << 24) =
   w2w b4 + 256w * w2w b5 + 65536w * w2w b6 + 16777216w * w2w b7` by BBLAST_TAC >>
  simp[w2w_def, word_mul_n2w, word_add_n2w]
QED

Theorem mods_bit:
  ((mods && 1w : word64) = 0w) <=> ~word_bit 0 mods
Proof
  BBLAST_TAC
QED

Theorem mods_bit2:
  ((mods && 4w : word64) = 0w) <=> ~word_bit 2 mods
Proof
  BBLAST_TAC
QED

(* A machine that has stopped: the VM sees a non-zero status and changes nothing. *)
Theorem vm_step_stopped:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat <> Running /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code ==>
  evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with locals := FEMPTY) /\ step fo host p s w = (s, w)
Proof
  rw[step_def] >> fs[rep_def, layout_def, ctrl_def] >> simp[vm_step_body_def] >> run_tac call_lems mem_ss >>
  fs[stat_code_0]
QED

val vm_concl = ``?ck M'. evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M' |>) /\
    frame k r m h p M' t.memory /\ t.clock <= ck + 200 /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step fo host p s w)) /\ SND (step fo host p s w) = w``;

(* The frame of a step that writes only words of its own, through the updates. *)
val frame0_tac = simp_tac std_ss [frame_def] >> rpt strip_tac >> imp_res_tac wr_facts >> fs[ctrl_def] >>
  simp[combinTheory.APPLY_UPDATE_THM];

(* rep, unfolded the way the leaves need it: every part read through the updates. *)
fun rep_tac extra =
  rw[rep_def] >> fs[layout_def, ctrl_def] >>
  simp ([combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, stat_code_def, goto_mem_def] @ extra) >>
  rw[] >> fs[] >> rpt (first_x_assum (drule_then strip_assume_tac)) >> fs[];

Theorem vm_step_no_fuel:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel = 0 /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code /\ 200 <= t.clock ==> ^vm_concl
Proof
  rw[step_def, step_cost_1] >> fs[rep_def, layout_def, ctrl_def, stat_code_def] >> simp[vm_step_body_def] >>
  run_tac call_lems mem_ss >> simp[panSemTheory.state_component_equality, PULL_EXISTS] >> rw[rep_def] >>
  simp[combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, stat_code_def] >> rw[] >> fs[] >> frame0_tac
QED

Theorem dec1[local]:
  0 < a ==> (n2w a + -1w : word64) = n2w (a - 1)
Proof
  strip_tac >> `a = (a - 1) + 1` by decide_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[GSYM word_add_n2w]
QED

Theorem nums[local]:
  a < 2 ** 64 /\ b < 2 ** 64 ==>
  ((n2w a : word64) = n2w b <=> a = b) /\ ((n2w a : word64) <+ n2w b <=> a < b) /\ ((n2w a : word64) >=+ n2w b <=> b <= a)
Proof
  rw[word_lo_n2w, word_hs_n2w]
QED

Theorem vm_step_bad_pc:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  ~(s.pc < p.code_len) /\ t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code /\ 200 <= t.clock ==> ^vm_concl
Proof
  rw[step_def, step_cost_1] >> fs[rep_def, layout_def, ctrl_def, stat_code_def] >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ ~((n2w s.pc : word64) <+ n2w p.code_len)` by simp[nums] >>
  simp[vm_step_body_def] >> run_tac call_lems (dec1 :: mem_ss) >>
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >> rw[rep_def] >>
  simp[combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, stat_code_def, dec1] >> rw[] >> fs[] >> frame0_tac
QED

(* ---- A running machine with an instruction to fetch ---- *)

(* The facts the evaluation reads, in the forms it reads them: the eight code bytes and the words around them. *)
Theorem code_bytes:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\ s.pc < p.code_len /\ j < 8 ==>
  mem_load_byte M dm be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j)) /\
  ~MEM (byte_align (c + (n2w s.pc << 3) + n2w j)) (ctrl k) /\
  (!i. i < 16 ==> byte_align (c + (n2w s.pc << 3) + n2w j) <> r + (n2w i << 3))
Proof
  rw[rep_def, layout_def, code_addr] >> first_x_assum irule >> simp[]
QED

(* ---- The data-memory bytes a load/store touches ---- *)

(* load_le reads the same word from two byte functions that agree over its range. *)
Theorem load_le_cong:
  !n f g a b. (!k. k < n ==> f (b + k) = g (a + k)) ==> load_le f b n = load_le g a n
Proof
  Induct >> rw[load_le_def] >>
  `f b = g a` by (qpat_x_assum `!k. k < SUC n ==> _` (qspec_then `0` mp_tac) >> simp[]) >> simp[] >>
  qpat_x_assum `!f g a b. _` (qspecl_then [`f`, `g`, `a + 1`, `b + 1`] mp_tac) >>
  impl_tac >- (rw[] >> qpat_x_assum `!k. k < SUC n ==> _` (qspec_then `k + 1` mp_tac) >> simp[]) >> simp[]
QED

(* A byte inside the instance's memory, addressed as the VM addresses it (base + ea + k). *)
Theorem rep_mem_byte:
  (!j. j < msz ==> mem_load_byte M dm be (mb + n2w j) = SOME (sm j)) /\ w2n ea + k < msz ==>
  mem_load_byte M dm be (mb + ea + n2w k) = SOME (sm (w2n ea + k))
Proof
  strip_tac >> `mb + ea + n2w k = mb + n2w (w2n ea + k)` by (Cases_on `ea` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >>
  pop_assum SUBST1_TAC >> first_x_assum (qspec_then `w2n ea + k` mp_tac) >> simp[]
QED

(* Everything a load of w bytes from ea reads is readable, when ea + w is in bounds. *)
Theorem rep_readable:
  (!j. j < msz ==> mem_load_byte M dm be (mb + n2w j) = SOME (sm j)) /\ w2n ea + w <= msz ==>
  !k. k < w ==> mem_load_byte M dm be (mb + ea + n2w k) <> NONE
Proof
  rpt strip_tac >> `w2n ea + k < msz` by decide_tac >> drule_all rep_mem_byte >> simp[]
QED

(* The value the VM loads (THE of the bytes) equals the machine's load_le on s.mem at ea. *)
Theorem rep_load_value:
  (!j. j < msz ==> mem_load_byte M dm be (mb + n2w j) = SOME (sm j)) /\ w2n ea + w <= msz ==>
  load_le (\k. THE (mem_load_byte M dm be (mb + ea + n2w k))) 0 w = load_le sm (w2n ea) w
Proof
  rpt strip_tac >> irule load_le_cong >> rw[] >> `w2n ea + k < msz` by decide_tac >>
  drule_all rep_mem_byte >> simp[]
QED

(* A load whose bytes come from the instance's memory: its value is the machine's load_le on s.mem, and readability is free. Folds
   rep_readable + rep_load_value onto funs' call_load_mem so a load opcode's proof has rep-shaped hypotheses. *)
Theorem call_load_rep:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord (mb + ea)) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)) /\ w2n ea + w2n n <= msz ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (\(res',st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (load_le sm (w2n ea) (w2n n))) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >>
  `load_le (\k. THE (mem_load_byte t.memory t.memaddrs t.be (mb + ea + n2w k))) 0 (w2n n) = load_le sm (w2n ea) (w2n n)`
     by (irule rep_load_value >> qexists_tac `msz` >> simp[]) >>
  `!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (mb + ea + n2w k) <> NONE`
     by (rpt strip_tac >> `w2n ea + k < msz`
            by (qpat_x_assum `k < w2n n` mp_tac >> qpat_x_assum `w2n ea + w2n n <= msz` mp_tac >> DECIDE_TAC) >>
         metis_tac[rep_readable]) >>
  `evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
     (\(res',st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
       (evaluate (p1, set_var rt (ValWord (load_le (\k. THE (mem_load_byte t.memory t.memaddrs t.be (mb + ea + n2w k))) 0 (w2n n)))
          (t with clock := t.clock - 1)))`
     by (irule call_load_mem >> rpt conj_tac >> (first_x_assum ACCEPT_TAC ORELSE asm_rewrite_tac[])) >>
  pop_assum (fn th => rewrite_tac[th]) >> asm_rewrite_tac[]
QED
