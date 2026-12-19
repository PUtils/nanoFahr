(* Pancake's memory and WebAssembly's, byte by byte: bytes_rel says that each byte of each word at an address in dm is the byte of
   WebAssembly's memory at that address less base. With base and dm's addresses multiples of 8 it is mem_rel, and it is what stores and
   host calls keep. *)
Theory panToWasmMem
Ancestors
  panSem panLang panToWasmProof wasmSem ancillaryOps byte alignment rich_list misc
Libs
  preamble wordsLib blastLib intLib

(* Where a Pancake address is in WebAssembly's memory. *)
Definition off_def:
  off (base:word64) a = w2n (a - base)
End

Definition bytes_rel_def:
  bytes_rel (base:word64) (dm : word64 set) (m : word64 -> 64 word_lab) (bs : word8 list) ⇔
    ∀a v. byte_align a ∈ dm ∧ m (byte_align a) = Word v ⇒
          off base a < LENGTH bs ∧ EL (off base a) bs = get_byte a v F
End

Theorem w2n_add_n2w:
  w2n (x:word64) + k < dimword (:64) ⇒ w2n (x + n2w k) = w2n x + k
Proof
  Cases_on ‘x’ \\ rw [wordsTheory.word_add_n2w]
QED

Theorem off_lt:
  off base a < dimword (:64)
Proof
  simp_tac std_ss [off_def, wordsTheory.w2n_lt]
QED

Theorem off_add:
  off base a + k < dimword (:64) ⇒ off base (a + n2w k) = off base a + k
Proof
  simp_tac std_ss [off_def] \\ strip_tac
  \\ ‘a + n2w k - base = (a - base) + n2w k’ by simp [] \\ pop_assum SUBST1_TAC \\ irule w2n_add_n2w \\ asm_rewrite_tac []
QED

Theorem off_w32:
  off base a < dimword (:32) ⇒ w2n (w2w (a - base) : word32) = off base a
Proof
  metis_tac [off_def, w2n_w2w_32]
QED

Theorem off_inj[simp]:
  off base a = off base b ⇔ a = b
Proof
  simp [off_def]
QED

Theorem aligned_mod:
  aligned 3 (x:word64) ⇒ w2n x MOD 8 = 0
Proof
  strip_tac
  \\ ‘n2w (w2n x MOD 8) = x && 7w’
    by (‘(8:num) = 2 ** 3’ by simp [] \\ pop_assum SUBST1_TAC \\ simp [GSYM wordsTheory.WORD_AND_EXP_SUB1])
  \\ ‘x && 7w = 0w’ by (pop_assum kall_tac \\ pop_assum mp_tac \\ simp [aligned_def, align_def] \\ BBLAST_TAC)
  \\ ‘w2n x MOD 8 < 8’ by simp []
  \\ ‘w2n (n2w (w2n x MOD 8) : word64) = 0’ by asm_simp_tac std_ss [wordsTheory.word_0_n2w]
  \\ pop_assum mp_tac \\ simp [wordsTheory.w2n_n2w]
QED

Theorem aligned_room:
  aligned 3 (x:word64) ⇒ w2n x + 8 ≤ dimword (:64)
Proof
  strip_tac \\ drule aligned_mod \\ ‘w2n x < dimword (:64)’ by simp [wordsTheory.w2n_lt]
  \\ pop_assum mp_tac \\ simp [] \\ intLib.ARITH_TAC
QED

Theorem off_aligned:
  aligned 3 base ∧ aligned 3 a ⇒ off base a MOD 8 = 0 ∧ off base a + 8 ≤ dimword (:64)
Proof
  strip_tac \\ ‘aligned 3 (a - base)’ by asm_simp_tac std_ss [aligned_add_sub_cor]
  \\ simp_tac std_ss [off_def] \\ metis_tac [aligned_mod, aligned_room]
QED

Theorem aligned_byte_align:
  aligned 3 (byte_align (a:word64))
Proof
  simp [byte_align_def, aligned_align]
QED

Theorem addr_split:
  (a:word64) = byte_align a + n2w (w2n a MOD 8)
Proof
  qspec_then ‘0w’ mp_tac (GEN_ALL byte_offset) \\ simp [aligned_0]
QED

(* An address's offset is its word's, plus which byte of the word it is. *)
Theorem off_split:
  aligned 3 base ⇒ off base a = off base (byte_align a) + w2n a MOD 8
Proof
  strip_tac \\ simp_tac std_ss [off_def] \\ irule w2n_byte_offset \\ asm_rewrite_tac []
  \\ irule aligned_room \\ asm_simp_tac std_ss [aligned_add_sub_cor, aligned_byte_align]
QED

Theorem byte_of_aligned:
  aligned 3 (a:word64) ∧ k < 8 ⇒ byte_align (a + n2w k) = a ∧ w2n (a + n2w k) MOD 8 = k
Proof
  strip_tac
  \\ ‘w2n (a + n2w k) = w2n a + k’ by (irule w2n_add_n2w \\ drule aligned_room \\ simp [])
  \\ drule aligned_mod \\ strip_tac
  \\ reverse conj_asm2_tac
  >- (asm_rewrite_tac [] \\ ntac 2 (pop_assum mp_tac) \\ qpat_x_assum ‘k < 8’ mp_tac \\ rpt (pop_assum kall_tac)
      \\ intLib.ARITH_TAC)
  \\ ‘n2w k <+ (8w:word64)’ by simp [wordsTheory.WORD_LO]
  \\ qabbrev_tac ‘x = (n2w k):word64’
  \\ pop_assum kall_tac \\ pop_assum mp_tac \\ qpat_x_assum ‘aligned 3 a’ mp_tac \\ rpt (pop_assum kall_tac)
  \\ simp [byte_align_def, aligned_def, align_def] \\ BBLAST_TAC
QED

Theorem mem_rel_bytes:
  aligned 3 base ∧ (∀a. a ∈ dm ⇒ aligned 3 a) ∧ LENGTH bs < dimword (:32) ⇒
  (mem_rel base dm m bs ⇔ bytes_rel base dm m bs)
Proof
  strip_tac \\ eq_tac
  >- (strip_tac \\ simp_tac std_ss [bytes_rel_def] \\ rpt gen_tac \\ strip_tac
      \\ drule_all mem_rel_byte \\ strip_tac
      \\ ‘off base (byte_align a) + 8 ≤ LENGTH bs’
        by (qpat_x_assum ‘mem_rel _ _ _ _’ (mp_tac o REWRITE_RULE [mem_rel_def, GSYM off_def])
            \\ disch_then drule_all \\ simp [])
      \\ ‘off base a < dimword (:32)’
        by (‘off base a = off base (byte_align a) + w2n a MOD 8’ by metis_tac [off_split]
            \\ ‘∃r. w2n a MOD 8 = r ∧ r < 8’ by simp [] \\ fs [])
      \\ drule off_w32 \\ strip_tac \\ metis_tac [])
  \\ strip_tac \\ simp_tac std_ss [mem_rel_def, GSYM off_def] \\ rpt gen_tac \\ strip_tac
  \\ ‘aligned 3 a’ by res_tac
  \\ ‘off base a MOD 8 = 0 ∧ off base a + 8 ≤ dimword (:64)’ by metis_tac [off_aligned]
  \\ ‘∀k. k < 8 ⇒ off base a + k < LENGTH bs ∧ EL (off base a + k) bs = get_byte (n2w k) w F’
    by (gen_tac \\ strip_tac \\ drule_all byte_of_aligned \\ strip_tac
        \\ ‘off base (a + n2w k) = off base a + k’ by (irule off_add \\ fs [])
        \\ qpat_x_assum ‘bytes_rel _ _ _ _’ (mp_tac o REWRITE_RULE [bytes_rel_def])
        \\ disch_then (qspecl_then [‘a + n2w k’, ‘w’] mp_tac) \\ asm_rewrite_tac [] \\ strip_tac
        \\ fs [] \\ simp [get_byte_def, byte_index_def])
  \\ conj_asm1_tac >- (first_x_assum (qspec_then ‘7’ mp_tac) \\ simp [])
  \\ irule LIST_EQ \\ rw [EL_TAKE, EL_DROP, word_to_bytes_def, EL_word_to_bytes_aux] \\ res_tac \\ fs []
QED

(* A word stored. *)
Theorem bytes_rel_store:
  bytes_rel base dm m bs ∧ a ∈ dm ∧ aligned 3 base ∧ (∀a. a ∈ dm ⇒ aligned 3 a) ⇒
  off base a + 8 ≤ LENGTH bs ∧
  bytes_rel base dm ((a =+ Word w) m)
    (TAKE (off base a) bs ++ word_to_bytes w F ++ DROP (off base a + 8) bs)
Proof
  strip_tac \\ ‘aligned 3 a’ by res_tac \\ ‘off base a MOD 8 = 0 ∧ off base a + 8 ≤ dimword (:64)’ by metis_tac [off_aligned]
  \\ conj_asm1_tac
  >- (‘byte_align (a + n2w 7) = a’ by metis_tac [byte_of_aligned, DECIDE “7 < 8n”]
      \\ ‘off base (a + n2w 7) = off base a + 7’ by (irule off_add \\ fs [])
      \\ Cases_on ‘m a’ \\ qpat_x_assum ‘bytes_rel _ _ _ _’ (mp_tac o REWRITE_RULE [bytes_rel_def])
      \\ disch_then (qspec_then ‘a + n2w 7’ mp_tac) \\ asm_rewrite_tac [] \\ simp [])
  \\ simp_tac std_ss [bytes_rel_def] \\ rpt gen_tac \\ strip_tac
  \\ rename1 ‘byte_align b ∈ dm’
  \\ ‘off base b = off base (byte_align b) + w2n b MOD 8’ by metis_tac [off_split]
  \\ ‘w2n b MOD 8 < 8’ by simp []
  \\ ‘off base (byte_align b) MOD 8 = 0’ by metis_tac [off_aligned]
  \\ Cases_on ‘byte_align b = a’
  >- (qabbrev_tac ‘r = w2n b MOD 8’
      \\ ‘get_byte b w F = get_byte (n2w r) w F’ by simp [get_byte_def, byte_index_def, Abbr ‘r’]
      \\ gvs [combinTheory.APPLY_UPDATE_THM]
      \\ simp [EL_APPEND_EQN, word_to_bytes_def, EL_word_to_bytes_aux, LENGTH_TAKE])
  \\ ‘m (byte_align b) = Word v’ by (qpat_x_assum ‘_ = Word v’ mp_tac \\ simp [combinTheory.APPLY_UPDATE_THM])
  \\ ‘off base b < LENGTH bs ∧ EL (off base b) bs = get_byte b v F’ by (fs [bytes_rel_def])
  \\ ‘off base (byte_align b) ≠ off base a’ by simp []
  \\ ‘off base b < off base a ∨ off base a + 8 ≤ off base b’
    by (qpat_x_assum ‘off base b = _’ SUBST1_TAC \\ pop_assum mp_tac
        \\ qpat_x_assum ‘_ < 8’ mp_tac \\ qpat_x_assum ‘off base (byte_align b) MOD 8 = 0’ mp_tac
        \\ qpat_x_assum ‘off base a MOD 8 = 0’ mp_tac
        \\ qspec_tac (‘w2n b MOD 8’, ‘r’) \\ qspec_tac (‘off base (byte_align b)’, ‘y’)
        \\ qspec_tac (‘off base a’, ‘x’) \\ rpt (pop_assum kall_tac) \\ intLib.ARITH_TAC)
  \\ qpat_x_assum ‘off base b = _’ kall_tac
  \\ simp [EL_APPEND_EQN, LENGTH_TAKE, EL_TAKE, EL_DROP]
QED

(* A byte stored. *)
Theorem bytes_rel_store_byte:
  bytes_rel base dm m bs ∧ mem_store_byte m dm F a b = SOME m' ⇒
  off base a < LENGTH bs ∧ bytes_rel base dm m' (LUPDATE b (off base a) bs)
Proof
  strip_tac \\ gvs [mem_store_byte_def, AllCaseEqs()]
  \\ conj_asm1_tac >- (fs [bytes_rel_def])
  \\ simp_tac std_ss [bytes_rel_def] \\ rpt gen_tac \\ strip_tac
  \\ rename1 ‘byte_align e ∈ dm’
  \\ Cases_on ‘e = a’
  >- gvs [combinTheory.APPLY_UPDATE_THM, EL_LUPDATE, get_byte_set_byte]
  \\ simp [EL_LUPDATE]
  \\ Cases_on ‘byte_align a = byte_align e’
  >- (‘w2n a MOD 8 ≠ w2n e MOD 8’ by metis_tac [addr_split]
      \\ ‘off base e < LENGTH bs ∧ EL (off base e) bs = get_byte e v F’ by (fs [bytes_rel_def])
      \\ gvs [combinTheory.APPLY_UPDATE_THM, get_byte_set_byte_irrelevant])
  \\ gvs [combinTheory.APPLY_UPDATE_THM] \\ fs [bytes_rel_def]
QED

(* A host call's arrays. *)
Theorem bytes_rel_read:
  ∀n a bytes.
    bytes_rel base dm m bs ∧ LENGTH bs < dimword (:32) ∧
    read_bytearray a n (mem_load_byte m dm F) = SOME bytes ⇒
    (n = 0 ∨ off base a + n ≤ LENGTH bs) ∧ bytes = TAKE n (DROP (off base a) bs) ∧
    LENGTH bytes = n ∧ ∀k. k < n ⇒ byte_align (a + n2w k) ∈ dm
Proof
  Induct \\ simp [read_bytearray_def] \\ rpt gen_tac \\ strip_tac
  \\ gvs [AllCaseEqs(), mem_load_byte_def]
  \\ first_x_assum drule \\ strip_tac
  \\ ‘off base a < LENGTH bs ∧ EL (off base a) bs = get_byte a v F’ by fs [bytes_rel_def]
  \\ ‘off base (a + 1w) = off base a + 1’ by (irule off_add \\ fs [])
  \\ ‘DROP (off base a) bs = EL (off base a) bs :: DROP (off base a + 1) bs’ by simp [DROP_EL_CONS]
  \\ fs [] \\ rpt conj_tac \\ TRY (Cases_on ‘n’ \\ fs [] \\ NO_TAC)
  \\ Cases \\ simp [] \\ strip_tac \\ first_x_assum drule \\ simp [wordsTheory.n2w_SUC]
QED

Theorem bytes_rel_write:
  ∀ws a.
    bytes_rel base dm m bs ∧ LENGTH bs < dimword (:32) ∧
    (∀k. k < LENGTH ws ⇒ byte_align (a + n2w k) ∈ dm) ⇒
    bytes_rel base dm (write_bytearray a ws m dm F)
      (TAKE (off base a) bs ++ ws ++ DROP (off base a + LENGTH ws) bs)
Proof
  Induct \\ simp [write_bytearray_def] \\ rpt strip_tac
  \\ first_x_assum (qspec_then ‘a + 1w’ mp_tac)
  \\ impl_tac >- (rw [] \\ first_x_assum (qspec_then ‘SUC k’ mp_tac) \\ simp [wordsTheory.n2w_SUC])
  \\ strip_tac
  \\ ‘byte_align a ∈ dm’ by (first_x_assum (qspec_then ‘0’ mp_tac) \\ simp [])
  \\ ‘off base a < LENGTH bs’ by (Cases_on ‘m (byte_align a)’ \\ fs [bytes_rel_def])
  \\ ‘off base (a + 1w) = off base a + 1’ by (irule off_add \\ fs [])
  \\ ‘∃m'. mem_store_byte (write_bytearray (a + 1w) ws m dm F) dm F a h = SOME m'’
    by (simp [mem_store_byte_def] \\ Cases_on ‘write_bytearray (a + 1w) ws m dm F (byte_align a)’ \\ simp [])
  \\ drule_all bytes_rel_store_byte \\ strip_tac \\ fs []
  \\ qpat_x_assum ‘bytes_rel _ _ m' _’ mp_tac
  \\ qmatch_goalsub_abbrev_tac ‘bytes_rel _ _ _ l1 ⇒ bytes_rel _ _ _ l2’
  \\ qsuff_tac ‘l1 = l2’ >- simp []
  \\ unabbrev_all_tac
  \\ ‘TAKE (off base a + 1) bs = TAKE (off base a) bs ++ [EL (off base a) bs]’ by simp [TAKE_EL_SNOC]
  \\ simp [LUPDATE_APPEND, LENGTH_TAKE, LUPDATE_def, ADD1]
QED
