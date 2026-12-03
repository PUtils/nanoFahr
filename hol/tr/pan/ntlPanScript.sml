(* Backend A: NTL to Pancake, as a dispatch loop (docs/design/translator.md).

   The generated function runs on vm.pnk's control block at k, as vm_fast does. The sixteen registers, the pc and the fuel live in
   locals. A while loop picks the block for the pc by a binary tree. A block is one segment per instruction it covers, each the Pancake
   for that instruction's NTL operations behind one guard: the fuel test and, for an access, the bounds test. When a guard fails, or a
   segment is one the backend does not translate, the segment leaves the loop with its pc, and so does a pc outside the code. Behind the
   loop is the program's one hand-over: the registers, the pc and the fuel are written back, and vm.pnk's vm_step, already proved to take
   exactly the machine's step, takes it. An outer loop then starts the blocks again, until the machine stops. *)
Theory ntlPan
Ancestors
  panSem panLang vmProg machine vmStep vmLoop ntl ntlMerge
Libs
  preamble wordsLib

(* ---- Names ---- *)

Definition reg_names_def:
  reg_names : mlstring list = [«x0»; «x1»; «x2»; «x3»; «x4»; «x5»; «x6»; «x7»;
                               «x8»; «x9»; «x10»; «x11»; «x12»; «x13»; «x14»; «x15»]
End

Definition reg_nm_def:
  reg_nm a = EL a reg_names
End

Definition rv_def:
  rv a : 64 panLang$exp = Var Local (reg_nm a)
End

Definition lv_def:
  lv x : 64 panLang$exp = Var Local x
End

(* The word at k + off. *)
Definition kw_def:
  kw (off : word64) : 64 panLang$exp = panLang$Load One (Op asm$Add [lv «k»; Const off])
End

(* Register i's word in memory. *)
Definition ra_def:
  ra i : 64 panLang$exp = Op asm$Add [lv «r»; Const (n2w (8 * i))]
End

Definition seqs_def:
  seqs ([] : 64 panLang$prog list) = panLang$Skip /\ seqs [c] = c /\ seqs (c :: cs) = Seq c (seqs cs)
End

(* ---- Hand-over ---- *)

(* Write the state back, let vm_step take the instruction at pcx, read the state again, and go round the loop, or leave it if the
   machine has stopped. *)
Definition flush_def:
  flush (pcx : 64 panLang$exp) =
    seqs (MAP (\i. panLang$Store (ra i) (rv i)) (COUNT_LIST 16) ++
          [panLang$Store (lv «k») pcx; panLang$Store (Op asm$Add [lv «k»; Const 8w]) (lv «fuel»)])
End

Definition reload_def:
  reload =
    seqs (MAP (\i. Assign Local (reg_nm i) (panLang$Load One (ra i))) (COUNT_LIST 16) ++
          [Assign Local «pc» (kw 0w); Assign Local «fuel» (kw 8w);
           If (Cmp Equal (kw 16w) (Const 0w)) Continue Break])
End

Definition handover_def:
  handover pcx = Seq (flush pcx) (DecCall «z» One «vm_step» [lv «k»] reload)
End

(* What a segment does instead of a hand-over of its own: out of the blocks' loop, to the hand-over behind it. *)
Definition leave_def:
  leave j : 64 panLang$prog = Seq (Assign Local «pc» (Const (n2w j))) Break
End

(* ---- One segment ---- *)

Definition alu_exp_def:
  alu_exp f (x : 64 panLang$exp) y =
    case f of
    | machine$Add => SOME (Op asm$Add [x; y]) | machine$Sub => SOME (Op asm$Sub [x; y]) | machine$Mul => SOME (Panop panLang$Mul [x; y])
    | machine$And => SOME (Op asm$And [x; y]) | machine$Or => SOME (Op asm$Or [x; y]) | machine$Xor => SOME (Op asm$Xor [x; y])
    | machine$Shl => SOME (Shift Lsl x (Op asm$And [y; Const 63w])) | machine$Shr => SOME (Shift Lsr x (Op asm$And [y; Const 63w]))
    | machine$Sra => SOME (Shift Asr x (Op asm$And [y; Const 63w]))
    | machine$Ltu => SOME (Cmp Lower x y) | machine$Eq => SOME (Cmp Equal x y) | machine$Slt => SOME (Cmp Less x y)
    | _ => NONE
End

(* A register operation, inline. *)
Definition op_code_def:
  op_code op =
    case op of
    | NLi a imm => if a < 16 then SOME (Assign Local (reg_nm a) (Const (sw2sw imm))) else NONE
    | NMov a b => if a < 16 /\ b < 16 then SOME (Assign Local (reg_nm a) (rv b)) else NONE
    | NAlu f a b c => if a < 16 /\ b < 16 /\ c < 16 then OPTION_MAP (Assign Local (reg_nm a)) (alu_exp f (rv b) (rv c)) else NONE
    | NSetReg a v => if a < 16 then SOME (Assign Local (reg_nm a) (Const v)) else NONE
    | _ => NONE
End

Definition fuel_low_def:
  fuel_low c : 64 panLang$exp = Cmp Lower (lv «fuel») (Const (n2w c))
End

Definition charge_def:
  charge c = Assign Local «fuel» (Op asm$Sub [lv «fuel»; Const (n2w c)])
End

Definition ea_exp_def:
  ea_exp b (imm : word32) : 64 panLang$exp = Op asm$Add [rv b; Const (sw2sw imm)]
End

(* The access of nb bytes at the address is outside the instance's memory. *)
Definition oob_def:
  oob b imm nb : 64 panLang$exp =
    Op asm$Or [Cmp Lower (lv «msz») (ea_exp b imm); Cmp Lower (Op asm$Sub [lv «msz»; ea_exp b imm]) (Const (n2w nb))]
End

(* An access, its bounds already tested. *)
Definition mem_code_def:
  mem_code b imm nb mop =
    case mop of
    | NLoad wd a b' imm' =>
        if b' = b /\ imm' = imm /\ nb = width_bytes wd /\ a < 16 /\ b < 16 then
          SOME (DecCall «t» One «load_le» [Op asm$Add [lv «m»; ea_exp b imm]; Const (n2w nb)] (Assign Local (reg_nm a) (lv «t»)))
        else NONE
    | NStore wd a b' imm' =>
        if b' = b /\ imm' = imm /\ nb = width_bytes wd /\ a < 16 /\ b < 16 then
          SOME (DecCall «t» One «store_le» [Op asm$Add [lv «m»; ea_exp b imm]; Const (n2w nb); rv a] panLang$Skip)
        else NONE
    | _ => NONE
End

(* A segment's guard and body: the instruction's fuel charge, then its operations, when the backend translates them all. *)
Definition seg_body_def:
  seg_body ops =
    case ops of
    | NCharge c j :: rest =>
        (case rest of
         | [] => SOME (fuel_low c, charge c)
         | [op] => OPTION_MAP (\b. (fuel_low c, Seq (charge c) b)) (op_code op)
         | [NCheck b imm nb j'; mop] => OPTION_MAP (\a. (Op asm$Or [fuel_low c; oob b imm nb], Seq (charge c) a)) (mem_code b imm nb mop)
         | _ => NONE)
    | _ => NONE
End

(* An exit: an extra guard, and the code that sets the pc and goes round the loop. A jump to a register needs its target inside the
   code; the others are decided here. *)
Definition exit_code_def:
  exit_code n x =
    case x of
    | XGoto t pc => if t < n then SOME (Const 0w, Seq (Assign Local «pc» (Const (n2w t))) Continue) else NONE
    | XBranch a t1 t2 pc =>
        if a < 16 /\ t1 < n /\ t2 < n then
          SOME (Const 0w, Seq (If (rv a) (Assign Local «pc» (Const (n2w t1))) (Assign Local «pc» (Const (n2w t2)))) Continue)
        else NONE
    | XJump a pc => if a < 16 then SOME (Cmp NotLower (rv a) (Const (n2w n)), Seq (Assign Local «pc» (rv a)) Continue) else NONE
    | _ => NONE
End

(* A segment that falls through to the next instruction. *)
Definition mid_code_def:
  mid_code j ops =
    case seg_body ops of
    | SOME (g, b) => If g (leave j) b
    | NONE => leave j
End

(* The last segment of a block, with the block's exit. A jump to a register is evaluated before the body, so it is taken inline only
   when the body is the charge alone. *)
Definition last_code_def:
  last_code n j (ops, x) =
    case (seg_body ops, exit_code n x) of
    | (SOME (g, b), SOME (g', e)) =>
        if (case x of XJump _ _ => LENGTH ops = 1 | _ => T) then If (Op asm$Or [g; g']) (leave j) (Seq b e)
        else leave j
    | _ => leave j
End

(* ---- Blocks, the tree, the loop ---- *)

(* The block at i covering l instructions: i, i + 1, ..., each instruction's NTL block from the translator. *)
Definition blk_code_def:
  blk_code p i 0 = leave i /\
  blk_code p i (SUC 0) = last_code p.code_len i (tr_block p i) /\
  blk_code p i (SUC (SUC l)) = Seq (mid_code i (FST (tr_block p i))) (blk_code p (i + 1) (SUC l))
End

(* The block for the pc, which is known to be one of the n from lo. *)
Definition tree_def:
  tree f lo n =
    if n <= 1 then f lo
    else let h = n DIV 2 in If (Cmp Lower (lv «pc») (Const (n2w (lo + h)))) (tree f lo h) (tree f (lo + h) (n - h))
Termination
  WF_REL_TAC `measure (\(f, lo, n). n)` >> rw[] >>
  `n DIV 2 < n` by (irule DIV_LESS >> decide_tac) >>
  `0 < n DIV 2` by ((simp[X_LT_DIV] >> NO_TAC) ORELSE (rw[X_LT_DIV] >> decide_tac)) >> decide_tac
End

(* The blocks' loop: while the pc is in the code and no segment leaves. *)
Definition blocks_def:
  blocks L p =
    While (Cmp Lower (lv «pc») (Const (n2w p.code_len))) (tree (\i. blk_code p i (mlen L p i)) 0 p.code_len)
End

Definition loop_body_def:
  loop_body L p = Seq (blocks L p) (handover (lv «pc»))
End

Definition decs_def:
  decs [] c = c /\ decs ((x, e) :: ds) c = Dec x One e (decs ds c)
End

(* The function: read the control block into locals, then the loop while the machine runs. *)
Definition tr_body_def:
  tr_body L p =
    decs ([(«r», kw 32w); («m», kw 40w); («msz», kw 48w); («pc», kw 0w); («fuel», kw 8w)] ++
          MAP (\i. (reg_nm i, panLang$Load One (ra i))) (COUNT_LIST 16))
         (Seq (If (Cmp Equal (kw 16w) (Const 0w)) (While (Const 1w) (loop_body L p)) panLang$Skip) (Return (Const 0w)))
End

(* ---- Facts about the names ---- *)

Theorem reg_names_distinct:
  ALL_DISTINCT reg_names /\ LENGTH reg_names = 16 /\
  ~MEM «k» reg_names /\ ~MEM «r» reg_names /\ ~MEM «m» reg_names /\ ~MEM «msz» reg_names /\ ~MEM «pc» reg_names /\
  ~MEM «fuel» reg_names /\ ~MEM «z» reg_names /\ ~MEM «t» reg_names
Proof
  EVAL_TAC
QED

Theorem reg_nm_inj:
  a < 16 /\ b < 16 ==> (reg_nm a = reg_nm b <=> a = b)
Proof
  rw[reg_nm_def] >> metis_tac[reg_names_distinct, ALL_DISTINCT_EL_IMP]
QED

Theorem reg_nm_other:
  a < 16 ==> reg_nm a <> «k» /\ reg_nm a <> «r» /\ reg_nm a <> «m» /\ reg_nm a <> «msz» /\ reg_nm a <> «pc» /\
             reg_nm a <> «fuel» /\ reg_nm a <> «z» /\ reg_nm a <> «t»
Proof
  strip_tac >> `MEM (reg_nm a) reg_names` by (simp[reg_nm_def, MEM_EL] >> metis_tac[reg_names_distinct]) >>
  metis_tac[reg_names_distinct]
QED
