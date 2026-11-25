(* The channel between a nanoFahr instance and its FahrGPU instance (docs/design/graphics.md), as a sequential semantics: each
   operation takes effect when it is made, in the order made, on the instance's memory and the GPU's state. No Pancake yet, and no
   nanoFahr machine: the CPU side is a byte array like the instance's memory, so that the two-machine proof can later put the two
   together.

   Every operation is total: one whose arguments are out of range, or beyond what the host granted, is refused with a reason and
   changes nothing. *)
Theory gpuChannel
Ancestors
  gpuMachine words list rich_list arithmetic indexedLists
Libs
  wordsLib blastLib

(* ---- The kernel format ----

   A kernel is a list of 32-bit words, little-endian in the bytes: the workgroup memory's size, then the body in prefix order, each
   node a tag followed by its fields. Numbers are words, so registers and bounds are below 2^32, and buffers below 2^32 - 1. *)

(* A space is one word, as the loader reads it: 0 for workgroup memory, b + 1 for buffer b. *)
Definition enc_space_def:
  enc_space Shared = [0w] /\
  enc_space (Buf b) = [n2w (b + 1)] : word32 list
End

Definition enc_exp_def:
  enc_exp (Const w) = [0w; w] /\
  enc_exp (Reg r) = [1w; n2w r] /\
  enc_exp GlobalId = [2w] /\
  enc_exp LocalId = [3w] /\
  enc_exp GroupId = [4w] /\
  enc_exp GroupSize = [5w] /\
  enc_exp NumGroups = [6w] /\
  enc_exp (Un op e) = 7w :: n2w (unop2num op) :: enc_exp e /\
  enc_exp (Bin op e1 e2) = 8w :: n2w (binop2num op) :: enc_exp e1 ++ enc_exp e2 : word32 list
End

Definition enc_stmt_def:
  enc_stmt Skip = [0w] /\
  enc_stmt (Set r e) = 1w :: n2w r :: enc_exp e /\
  enc_stmt (Load r sp e) = 2w :: n2w r :: enc_space sp ++ enc_exp e /\
  enc_stmt (Store sp e1 e2) = 3w :: enc_space sp ++ enc_exp e1 ++ enc_exp e2 /\
  enc_stmt (Atomic op sp e1 e2) = 4w :: n2w (aop2num op) :: enc_space sp ++ enc_exp e1 ++ enc_exp e2 /\
  enc_stmt Barrier = [5w] /\
  enc_stmt (Seq s1 s2) = 6w :: enc_stmt s1 ++ enc_stmt s2 /\
  enc_stmt (If e s1 s2) = 7w :: enc_exp e ++ enc_stmt s1 ++ enc_stmt s2 /\
  enc_stmt (Loop r k s) = 8w :: n2w r :: n2w k :: enc_stmt s : word32 list
End

Definition enc_kernel_def:
  enc_kernel k = n2w k.shared :: enc_stmt k.body
End

Definition dec_space_def:
  dec_space (ws : word32 list) =
    case ws of
      t :: r => if t = 0w then SOME (Shared, r) else SOME (Buf (w2n t - 1), r)
    | [] => NONE
End

(* Decoding is by fuel, the number of words left, since every node takes at least one. *)
Definition dec_exp_def:
  dec_exp 0 (ws : word32 list) = NONE /\
  dec_exp (SUC f) ws =
    case ws of
      [] => NONE
    | t :: ws =>
      if t = 0w then (case ws of w :: r => SOME (Const w, r) | [] => NONE)
      else if t = 1w then (case ws of w :: r => SOME (Reg (w2n w), r) | [] => NONE)
      else if t = 2w then SOME (GlobalId, ws)
      else if t = 3w then SOME (LocalId, ws)
      else if t = 4w then SOME (GroupId, ws)
      else if t = 5w then SOME (GroupSize, ws)
      else if t = 6w then SOME (NumGroups, ws)
      else if t = 7w then
        (case ws of
           c :: r =>
             if w2n c < 9 then
               (case dec_exp f r of NONE => NONE | SOME (e, r) => SOME (Un (num2unop (w2n c)) e, r))
             else NONE
         | [] => NONE)
      else if t = 8w then
        (case ws of
           c :: r =>
             if w2n c < 26 then
               (case dec_exp f r of
                  NONE => NONE
                | SOME (e1, r) =>
                    case dec_exp f r of NONE => NONE | SOME (e2, r) => SOME (Bin (num2binop (w2n c)) e1 e2, r))
             else NONE
         | [] => NONE)
      else NONE
End

Definition dec_stmt_def:
  dec_stmt 0 (ws : word32 list) = NONE /\
  dec_stmt (SUC f) ws =
    case ws of
      [] => NONE
    | t :: ws =>
      if t = 0w then SOME (Skip, ws)
      else if t = 1w then
        (case ws of
           r :: ws => (case dec_exp f ws of NONE => NONE | SOME (e, ws) => SOME (Set (w2n r) e, ws))
         | [] => NONE)
      else if t = 2w then
        (case ws of
           r :: ws =>
             (case dec_space ws of
                NONE => NONE
              | SOME (sp, ws) => case dec_exp f ws of NONE => NONE | SOME (e, ws) => SOME (Load (w2n r) sp e, ws))
         | [] => NONE)
      else if t = 3w then
        (case dec_space ws of
           NONE => NONE
         | SOME (sp, ws) =>
             case dec_exp f ws of
               NONE => NONE
             | SOME (e1, ws) => case dec_exp f ws of NONE => NONE | SOME (e2, ws) => SOME (Store sp e1 e2, ws))
      else if t = 4w then
        (case ws of
           c :: ws =>
             if w2n c < 8 then
               (case dec_space ws of
                  NONE => NONE
                | SOME (sp, ws) =>
                    case dec_exp f ws of
                      NONE => NONE
                    | SOME (e1, ws) =>
                        case dec_exp f ws of
                          NONE => NONE
                        | SOME (e2, ws) => SOME (Atomic (num2aop (w2n c)) sp e1 e2, ws))
             else NONE
         | [] => NONE)
      else if t = 5w then SOME (Barrier, ws)
      else if t = 6w then
        (case dec_stmt f ws of
           NONE => NONE
         | SOME (s1, ws) => case dec_stmt f ws of NONE => NONE | SOME (s2, ws) => SOME (Seq s1 s2, ws))
      else if t = 7w then
        (case dec_exp f ws of
           NONE => NONE
         | SOME (e, ws) =>
             case dec_stmt f ws of
               NONE => NONE
             | SOME (s1, ws) => case dec_stmt f ws of NONE => NONE | SOME (s2, ws) => SOME (If e s1 s2, ws))
      else if t = 8w then
        (case ws of
           r :: k :: ws => (case dec_stmt f ws of NONE => NONE | SOME (s, ws) => SOME (Loop (w2n r) (w2n k) s, ws))
         | _ => NONE)
      else NONE
End

(* A kernel's words, all of them used, and the loader's syntactic check. *)
Definition dec_kernel_def:
  dec_kernel (ws : word32 list) =
    case ws of
      [] => NONE
    | sh :: ws =>
        case dec_stmt (LENGTH ws) ws of
          SOME (s, []) => let k = <| body := s ; shared := w2n sh |> in if kernel_ok k then SOME k else NONE
        | _ => NONE
End

(* ---- Bytes and words ---- *)

(* The little-endian word at byte a, and byte j of a word. *)
Definition get_word_def:
  get_word (m : num -> word8) a : word32 =
    ((m (a + 3) @@ ((m (a + 2) @@ ((m (a + 1) @@ m a) : word16)) : 24 word)) : word32)
End

Definition byte_def:
  byte (w : word32) j : word8 = w2w (w >>> (8 * j))
End

Definition words_of_def:
  words_of m a len = GENLIST (\i. get_word m (a + 4 * i)) len
End

(* ---- The channel ---- *)

(* The CPU side: the instance's memory, bytes 0 to size - 1, as in nanoFahr. *)
Datatype: host = <| mem : num -> word8 ; size : num |>
End

(* The GPU side: buffers by handle, loaded kernels by handle, and the image last presented. *)
Datatype: gpu = <| bufs : word32 list list ; kernels : kernel list ; frame : (num # num # word32 list) option |>
End

(* What the host grants with the capability, each limit checked on its own: how many words of buffers, how many thread steps one
   dispatch may take, how many buffers and how many kernels, how many cells the loaded kernels' nodes take, and how many cells one
   dispatch's working space (every thread's registers and frames, and the workgroup memory) takes. *)
Datatype:
  grant = <| max_words : num ; max_work : num ; max_buffers : num ; max_kernels : num ; max_kernel_cells : num ; max_scratch : num |>
End

Datatype:
  op = Create num                                 (* n words *)
     | Upload num num num num                     (* buffer, word offset, byte address, words *)
     | LoadKernel num num                         (* byte address, bytes *)
     | Dispatch num num num (num list) (num list) (* kernel, workgroups, threads per workgroup, buffers, bounds *)
     | Download num num num num                   (* buffer, word offset, byte address, words *)
     | Present num num num                        (* buffer, width, height *)
End

Datatype: refusal = NoBuffer | NoKernel | NoRoom | OutOfRange | BadKernel | TooMuchWork | BadShape
End

Datatype: reply = Handle num | Ok | Refused refusal
End

Definition buf_words_def:
  buf_words g = SUM (MAP LENGTH g.bufs)
End

(* The cells a kernel's tree takes in the loader's block, eight of them the block's own; one more than the highest register named; and
   how many frames running a statement can need. As the loader counts them, in gpuLoad's scells and snr and gpuRep's sdepth. *)
Definition exp_cells_def:
  exp_cells (Un op e) = exp_cells e + 3 /\
  exp_cells (Bin op e1 e2) = exp_cells e1 + exp_cells e2 + 4 /\
  exp_cells (Const w) = (2 : num) /\ exp_cells (Reg r) = 2 /\
  exp_cells _ = 1
End

Definition stmt_cells_def:
  stmt_cells (Set r e) = exp_cells e + (3 : num) /\
  stmt_cells (Load r sp e) = exp_cells e + 4 /\
  stmt_cells (Store sp e1 e2) = exp_cells e1 + exp_cells e2 + 4 /\
  stmt_cells (Atomic op sp e1 e2) = exp_cells e1 + exp_cells e2 + 5 /\
  stmt_cells (Seq s1 s2) = stmt_cells s1 + stmt_cells s2 + 3 /\
  stmt_cells (If e s1 s2) = exp_cells e + stmt_cells s1 + stmt_cells s2 + 4 /\
  stmt_cells (Loop r b s) = stmt_cells s + 4 /\
  stmt_cells _ = 1
End

Definition kernel_cells_def:
  kernel_cells k = stmt_cells k.body + 8
End

Definition kernels_cells_def:
  kernels_cells g = SUM (MAP kernel_cells g.kernels)
End

Definition exp_regs_n_def:
  exp_regs_n (Reg r) = r + 1 /\
  exp_regs_n (Un op e) = exp_regs_n e /\
  exp_regs_n (Bin op e1 e2) = MAX (exp_regs_n e1) (exp_regs_n e2) /\
  exp_regs_n _ = 0
End

Definition stmt_regs_n_def:
  stmt_regs_n (Set r e) = MAX (r + 1) (exp_regs_n e) /\
  stmt_regs_n (Load r sp e) = MAX (r + 1) (exp_regs_n e) /\
  stmt_regs_n (Store sp e1 e2) = MAX (exp_regs_n e1) (exp_regs_n e2) /\
  stmt_regs_n (Atomic op sp e1 e2) = MAX (exp_regs_n e1) (exp_regs_n e2) /\
  stmt_regs_n (Seq s1 s2) = MAX (stmt_regs_n s1) (stmt_regs_n s2) /\
  stmt_regs_n (If e s1 s2) = MAX (exp_regs_n e) (MAX (stmt_regs_n s1) (stmt_regs_n s2)) /\
  stmt_regs_n (Loop r b s) = MAX (r + 1) (stmt_regs_n s) /\
  stmt_regs_n _ = 0
End

Definition frames_n_def:
  frames_n (Seq s1 s2) = MAX (frames_n s1 + 1) (frames_n s2) /\
  frames_n (If e s1 s2) = MAX (frames_n s1) (frames_n s2) /\
  frames_n (Loop r b s) = frames_n s + 1 /\
  frames_n _ = 1
End

(* A dispatch's working space, in the order the loader lays it out: every thread's registers, its frames of five cells, and its
   count, then the workgroup memory. *)
Definition scratch_cells_def:
  scratch_cells k gs = gs * stmt_regs_n k.body + gs * frames_n k.body * 5 + gs + k.shared
End

(* Words off to off + len - 1 of buffer b replaced by ws. *)
Definition put_words_def:
  put_words off (ws : word32 list) (b : word32 list) =
    GENLIST (\i. if off <= i /\ i < off + LENGTH ws then EL (i - off) ws else EL i b) (LENGTH b)
End

Definition put_bytes_def:
  put_bytes a (ws : word32 list) (m : num -> word8) =
    \x. if a <= x /\ x < a + 4 * LENGTH ws then byte (EL ((x - a) DIV 4) ws) ((x - a) MOD 4) else m x
End

Definition chan_step_def:
  chan_step gr op (h, g) =
    case op of
      Create n =>
        if buf_words g + n <= gr.max_words /\ LENGTH g.bufs < gr.max_buffers then
          (Handle (LENGTH g.bufs), h, g with bufs := g.bufs ++ [REPLICATE n 0w])
        else (Refused NoRoom, h, g)
    | Upload b off a len =>
        if ~(b < LENGTH g.bufs) then (Refused NoBuffer, h, g)
        else if off + len <= LENGTH (EL b g.bufs) /\ a + 4 * len <= h.size then
          (Ok, h, g with bufs := LUPDATE (put_words off (words_of h.mem a len) (EL b g.bufs)) b g.bufs)
        else (Refused OutOfRange, h, g)
    | LoadKernel a len =>
        if ~(a + len <= h.size /\ len MOD 4 = 0) then (Refused OutOfRange, h, g)
        else
          (case dec_kernel (words_of h.mem a (len DIV 4)) of
             NONE => (Refused BadKernel, h, g)
           | SOME k =>
               if LENGTH g.kernels < gr.max_kernels /\ kernels_cells g + kernel_cells k <= gr.max_kernel_cells then
                 (Handle (LENGTH g.kernels), h, g with kernels := g.kernels ++ [k])
               else (Refused NoRoom, h, g))
    | Dispatch kh ng gs hs bs =>
        if ~(kh < LENGTH g.kernels) then (Refused NoKernel, h, g)
        else if ~EVERY (\x. x < LENGTH g.bufs) hs then (Refused NoBuffer, h, g)
        else
          let k = EL kh g.kernels in
          if ~(dispatch_fuel (denv k g.bufs hs bs ng gs) k <= gr.max_work) then (Refused TooMuchWork, h, g)
          else if scratch_cells k gs <= gr.max_scratch then
            (Ok, h, g with bufs := dispatch k g.bufs hs bs ng gs)
          else (Refused NoRoom, h, g)
    | Download b off a len =>
        if ~(b < LENGTH g.bufs) then (Refused NoBuffer, h, g)
        else if off + len <= LENGTH (EL b g.bufs) /\ a + 4 * len <= h.size then
          (Ok, h with mem := put_bytes a (TAKE len (DROP off (EL b g.bufs))) h.mem, g)
        else (Refused OutOfRange, h, g)
    | Present b w ht =>
        if ~(b < LENGTH g.bufs) then (Refused NoBuffer, h, g)
        else if w * ht <= LENGTH (EL b g.bufs) then (Ok, h, g with frame := SOME (w, ht, TAKE (w * ht) (EL b g.bufs)))
        else (Refused BadShape, h, g)
End

(* A run of operations in the order the program makes them, with each reply. *)
Definition chan_run_def:
  chan_run gr [] st = ([], st) /\
  chan_run gr (op :: ops) st =
    let (r, st') = chan_step gr op st in
    let (rs, st'') = chan_run gr ops st' in (r :: rs, st'')
End

(* ---- What holds ---- *)

Theorem write_back_lengths:
  MAP LENGTH (write_back m bufs) = MAP LENGTH bufs
Proof
  rw[write_back_def, LIST_EQ_REWRITE, EL_MAP]
QED

Theorem put_words_length:
  LENGTH (put_words off ws b) = LENGTH b
Proof
  rw[put_words_def]
QED

Theorem lupdate_lengths:
  b < LENGTH l /\ LENGTH x = LENGTH (EL b l) ==> MAP LENGTH (LUPDATE x b l) = MAP LENGTH l
Proof
  rw[LUPDATE_MAP] >> `LENGTH (EL b l) = EL b (MAP LENGTH l)` by rw[EL_MAP] >> rw[LUPDATE_SAME]
QED

Theorem write_back_length:
  LENGTH (write_back m bufs) = LENGTH bufs /\
  !b. b < LENGTH bufs ==> LENGTH (EL b (write_back m bufs)) = LENGTH (EL b bufs)
Proof
  rw[write_back_def, EL_MAPi]
QED

(* No operation changes the size of the instance's memory or of a buffer, removes a buffer or a kernel, or takes the buffers beyond
   the grant; only Download changes the instance's memory, and only inside the range it names. *)
Theorem chan_step_frame:
  chan_step gr op (h, g) = (r, h', g') /\ buf_words g <= gr.max_words ==>
  h'.size = h.size /\
  buf_words g' <= gr.max_words /\
  LENGTH g.kernels <= LENGTH g'.kernels /\
  (!b. b < LENGTH g.bufs ==> b < LENGTH g'.bufs /\ LENGTH (EL b g'.bufs) = LENGTH (EL b g.bufs)) /\
  (!x. h'.mem x <> h.mem x ==> ?b off a len. op = Download b off a len /\ a <= x /\ x < a + 4 * len)
Proof
  strip_tac >> Cases_on `op` >> fs[chan_step_def] >> gvs[AllCaseEqs()] >>
  rw[buf_words_def, dispatch_def, write_back_lengths, write_back_length, SUM_APPEND, EL_APPEND1, EL_LUPDATE,
     put_words_length, lupdate_lengths, put_bytes_def] >>
  fs[buf_words_def] >> pop_assum mp_tac >> rw[]
QED

(* Nor beyond the other limits: how many buffers and kernels, and the kernels' cells. *)
Theorem chan_step_limits:
  chan_step gr op (h, g) = (r, h', g') /\ LENGTH g.bufs <= gr.max_buffers /\ LENGTH g.kernels <= gr.max_kernels /\
  kernels_cells g <= gr.max_kernel_cells ==>
  LENGTH g'.bufs <= gr.max_buffers /\ LENGTH g'.kernels <= gr.max_kernels /\ kernels_cells g' <= gr.max_kernel_cells
Proof
  strip_tac >> Cases_on `op` >> fs[chan_step_def] >> gvs[AllCaseEqs()] >>
  fs[kernels_cells_def, SUM_APPEND, dispatch_def, write_back_def]
QED

(* ---- A dispatch touches only the buffers it names ---- *)

(* Every update a kernel's thread makes is to a buffer the dispatch names, or to workgroup memory. *)
Theorem resolve_some[local]:
  resolve env th sp i = SOME a ==> (?h i. a = G h i /\ MEM h env.handles) \/ (?g i. a = S g i)
Proof
  Cases_on `sp` >> rw[resolve_def] >> metis_tac[MEM_EL]
QED

Theorem kstep_update:
  kstep env th = AUpdate a f x ==> (?h i. a = G h i /\ MEM h env.handles) \/ (?g i. a = S g i)
Proof
  rw[kstep_def] >> gvs[AllCaseEqs()] >> metis_tac[resolve_some]
QED

Theorem tstep_m[local]:
  (!th a f x. next th = AUpdate a f x ==> Q a) /\ ~Q b ==> (tstep next t s).m b = s.m b
Proof
  rw[tstep_def] >> CASE_TAC >> simp[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[]
QED

Theorem fixed_step_m[local]:
  (!th a f x. next th = AUpdate a f x ==> Q a) /\ ~Q b ==> (fixed_step next n gs s).m b = s.m b
Proof
  rw[fixed_step_def] >> CASE_TAC >> simp[] >> irule tstep_m >> metis_tac[]
QED

(* A word no update can name is the same after any run. *)
Theorem fixed_run_m:
  (!th a f x. next th = AUpdate a f x ==> Q a) /\ ~Q b ==> !k s. (fixed_run next n gs k s).m b = s.m b
Proof
  strip_tac >> Induct >> rw[fixed_run_def, FUNPOW_SUC] >> fs[fixed_run_def] >>
  irule EQ_TRANS >> first_x_assum (irule_at Any) >> irule fixed_step_m >> metis_tac[]
QED

(* A buffer the dispatch does not name comes out as it went in. *)
Theorem dispatch_frame:
  b < LENGTH bufs /\ ~MEM b hs ==> EL b (dispatch k bufs hs bs ng gs) = EL b bufs
Proof
  rw[dispatch_def, write_back_def, EL_MAPi, LIST_EQ_REWRITE] >>
  qmatch_goalsub_abbrev_tac `fixed_run nx nn gs fu s0` >>
  `(fixed_run nx nn gs fu s0).m (G b x) = s0.m (G b x)`
    by (irule fixed_run_m >> qexists_tac `\a. (?h i. a = G h i /\ MEM h hs) \/ ?g i. a = S g i` >>
        simp[Abbr `nx`] >> rw[] >> drule kstep_update >> simp[denv_def]) >>
  simp[Abbr `s0`, init_sys_def, buf_mem_def]
QED

(* So an operation changes buffer b only if it names it: Upload b, or a Dispatch on b. *)
Theorem chan_step_bufs:
  chan_step gr op (h, g) = (r, h', g') /\ b < LENGTH g.bufs /\
  (!off a len. op <> Upload b off a len) /\ (!kh ng gs hs bs. op = Dispatch kh ng gs hs bs ==> ~MEM b hs) ==>
  EL b g'.bufs = EL b g.bufs
Proof
  strip_tac >> Cases_on `op` >> fs[chan_step_def] >> gvs[AllCaseEqs()] >>
  rw[EL_APPEND1, EL_LUPDATE, dispatch_frame]
QED

(* ---- The format reads back ---- *)

Definition space_fits_def:
  space_fits (Buf b) = (b + 1 < dimword (:32)) /\ space_fits Shared = T
End

Definition exp_fits_def:
  exp_fits (Reg r) = (r < dimword (:32)) /\
  exp_fits (Un op e) = exp_fits e /\
  exp_fits (Bin op e1 e2) = (exp_fits e1 /\ exp_fits e2) /\
  exp_fits _ = T
End

(* Every number in the kernel is below 2^32, so it has a word in the format. *)
Definition stmt_fits_def:
  stmt_fits (Set r e) = (r < dimword (:32) /\ exp_fits e) /\
  stmt_fits (Load r sp e) = (r < dimword (:32) /\ space_fits sp /\ exp_fits e) /\
  stmt_fits (Store sp e1 e2) = (space_fits sp /\ exp_fits e1 /\ exp_fits e2) /\
  stmt_fits (Atomic op sp e1 e2) = (space_fits sp /\ exp_fits e1 /\ exp_fits e2) /\
  stmt_fits (Seq s1 s2) = (stmt_fits s1 /\ stmt_fits s2) /\
  stmt_fits (If e s1 s2) = (exp_fits e /\ stmt_fits s1 /\ stmt_fits s2) /\
  stmt_fits (Loop r k s) = (r < dimword (:32) /\ k < dimword (:32) /\ stmt_fits s) /\
  stmt_fits _ = T
End

Theorem enum_small[local]:
  unop2num u < 9 /\ binop2num b < 26 /\ aop2num a < 8
Proof
  Cases_on `u` >> Cases_on `b` >> Cases_on `a` >> EVAL_TAC
QED

Theorem enum_mod[local]:
  unop2num u MOD 4294967296 = unop2num u /\ binop2num b MOD 4294967296 = binop2num b /\
  aop2num a MOD 4294967296 = aop2num a
Proof
  rpt conj_tac >> irule LESS_MOD >> mp_tac enum_small >> decide_tac
QED

Theorem dec_enc_space[local]:
  space_fits sp ==> dec_space (enc_space sp ++ r) = SOME (sp, r)
Proof
  Cases_on `sp` >> rw[space_fits_def, enc_space_def, dec_space_def] >> fs[dimword_32]
QED

Theorem dec_enc_exp:
  !e f r. exp_fits e /\ LENGTH (enc_exp e) <= f ==> dec_exp f (enc_exp e ++ r) = SOME (e, r)
Proof
  Induct >> rw[enc_exp_def, exp_fits_def] >> Cases_on `f` >>
  simp[dec_exp_def, enum_small, enum_mod, num2unop_unop2num, num2binop_binop2num] >>
  `dec_exp n (enc_exp e ++ (enc_exp e' ++ r)) = SOME (e, enc_exp e' ++ r) /\ dec_exp n (enc_exp e' ++ r) = SOME (e', r)`
    by (rw[] >> first_x_assum irule >> fs[]) >> fs[]
QED

Theorem dec_enc_stmt:
  !s f r. stmt_fits s /\ LENGTH (enc_stmt s) <= f ==> dec_stmt f (enc_stmt s ++ r) = SOME (s, r)
Proof
  Induct >> rw[enc_stmt_def, stmt_fits_def] >> Cases_on `f` >>
  simp[dec_stmt_def, enum_small, enum_mod, num2aop_aop2num, dec_enc_space, dec_enc_exp] >>
  rpt (qpat_x_assum `!f r. _` (qspec_then `n` assume_tac)) >> gs[dec_enc_space, dec_enc_exp] >>
  REWRITE_TAC[GSYM APPEND_ASSOC] >>
  ASM_SIMP_TAC arith_ss [dec_enc_space, dec_enc_exp, optionTheory.option_case_def, pairTheory.pair_case_thm]
QED

(* A kernel the loader accepts whose numbers fit reads back as itself, from its words and from its bytes. *)
Theorem dec_enc_kernel:
  kernel_ok k /\ stmt_fits k.body /\ k.shared < dimword (:32) ==> dec_kernel (enc_kernel k) = SOME k
Proof
  rw[enc_kernel_def, dec_kernel_def] >>
  `<| body := k.body ; shared := k.shared |> = k` by rw[gpuMachineTheory.kernel_component_equality] >>
  qspecl_then [`k.body`, `LENGTH (enc_stmt k.body)`, `[]`] mp_tac dec_enc_stmt >> rw[] >>
  fs[]
QED

Definition bytes_of_def:
  bytes_of (ws : word32 list) = FLAT (MAP (\w. [byte w 0; byte w 1; byte w 2; byte w 3]) ws)
End

Theorem get_word_bytes[local]:
  (byte w 3 @@ ((byte w 2 @@ ((byte w 1 @@ byte w 0) : word16)) : 24 word)) : word32 = w
Proof
  rw[byte_def] >> BBLAST_TAC
QED

Theorem el_bytes_of[local]:
  !ws j q. j < LENGTH ws /\ q < 4 ==> EL (4 * j + q) (bytes_of ws) = byte (EL j ws) q
Proof
  Induct >> rw[bytes_of_def] >> Cases_on `j`
  >- (`q = 0 \/ q = 1 \/ q = 2 \/ q = 3` by decide_tac >> rw[]) >>
  `4 * SUC n + q = SUC (SUC (SUC (SUC (4 * n + q))))` by decide_tac >>
  pop_assum SUBST1_TAC >> fs[bytes_of_def]
QED

(* The words a kernel's bytes are read as, at any address of the instance's memory that holds them, are the kernel's words. *)
Theorem words_of_bytes:
  !ws a. (!i. i < 4 * LENGTH ws ==> m (a + i) = EL i (bytes_of ws)) ==> words_of m a (LENGTH ws) = ws
Proof
  rw[words_of_def, LIST_EQ_REWRITE] >> rename1 `j < LENGTH ws` >>
  `!q. q < 4 ==> m (a + 4 * j + q) = byte (EL j ws) q`
    by (rw[] >> `4 * j + q < 4 * LENGTH ws` by decide_tac >> res_tac >> fs[el_bytes_of]) >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_assum (qspec_then `3` mp_tac) >>
  `EL (4 * j) (bytes_of ws) = byte (EL j ws) 0` by (qspecl_then [`ws`, `j`, `0`] mp_tac el_bytes_of >> simp[]) >>
  simp[get_word_def, get_word_bytes]
QED

(* So LoadKernel of the bytes of a kernel the loader accepts, wherever they are in memory, loads exactly that kernel, if there is room. *)
Theorem load_kernel_bytes:
  kernel_ok k /\ stmt_fits k.body /\ k.shared < dimword (:32) /\
  LENGTH g.kernels < gr.max_kernels /\ kernels_cells g + kernel_cells k <= gr.max_kernel_cells /\
  len = LENGTH (bytes_of (enc_kernel k)) /\ a + len <= h.size /\
  (!i. i < len ==> h.mem (a + i) = EL i (bytes_of (enc_kernel k))) ==>
  chan_step gr (LoadKernel a len) (h, g) = (Handle (LENGTH g.kernels), h, g with kernels := g.kernels ++ [k])
Proof
  rw[] >>
  `!ws. LENGTH (bytes_of ws) = 4 * LENGTH ws` by (Induct >> fs[bytes_of_def]) >>
  fs[chan_step_def] >>
  `(4 * LENGTH (enc_kernel k)) MOD 4 = 0 /\ 4 * LENGTH (enc_kernel k) DIV 4 = LENGTH (enc_kernel k)`
    by (once_rewrite_tac[MULT_COMM] >> simp[MOD_EQ_0, MULT_DIV]) >>
  simp[] >> drule words_of_bytes >> simp[dec_enc_kernel]
QED
