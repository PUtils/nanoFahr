(* The .nfb file format: what a file means, and which files mean anything. Restates theories/File.v.

   A file is a 56-byte header, then the capabilities it requests, its code and the initial contents of memory, ending exactly at the end of
   the file. Everything is little endian.

     0   4  magic "NFAH"
     4   4  version
     8   8  code length, in instructions
    16   8  memory size, in bytes
    24   8  I/O buffer size, in bytes
    32   8  number of capabilities requested
    40   8  data length, in bytes
    48   8  optional modules it needs, one bit each: 1 is f64, 2 is q64
    56      capabilities, 4 bytes each, strictly increasing
            code, 8 bytes per instruction
            data, copied to address 0

   Code is not validated, because bad bytecode traps. A file can only request: the host decides, so a hostile file is exactly as dangerous
   as a hostile program, which the machine's theorems cover for every program. A file is a list of bytes, so unlike the Rocq version
   nothing here needs a hypothesis that its elements are bytes. *)
Theory file
Ancestors
  machine sorting
Libs
  wordsLib

Definition header_bytes_def:
  header_bytes = 56n
End

Definition magic_def:
  magic = 1212237390n
End

Definition version_def:
  version = 1n
End

Definition byte_at_def:
  byte_at (f:word8 list) (i:num) = if i < LENGTH f then EL i f else 0w
End

Definition le32_def:
  le32 f at = w2n (imm_of_bytes (byte_at f at) (byte_at f (at + 1)) (byte_at f (at + 2)) (byte_at f (at + 3)))
End

Definition le64_def:
  le64 f at = le32 f at + 4294967296 * le32 f (at + 4)
End

(* What the host is willing to load. Parsing cannot be called without saying. *)
Datatype: limits =
  <| max_code : num ; max_mem : num ; max_io : num ; max_caps : num ; allow_modules : word64 |>
End

Datatype: image =
  <| i_code_len : num ; i_mem_size : num ; i_io_cap : num ; i_cap_count : num ; i_data_len : num ; i_modules : word64 |>
End

Datatype: file_error = Truncated | BadMagic | BadVersion | TooLarge | BadData | BadLength | BadCaps | BadModules
End

Datatype: parsed = Rejected file_error | Accepted image
End

Definition cap_at_def:
  cap_at f k = le32 f (header_bytes + 4 * k)
End

(* The capabilities at k, k + 1, ... *)
Definition caps_from_def:
  caps_from f k 0 = [] /\ caps_from f k (SUC n) = cap_at f k :: caps_from f (k + 1) n
End

Definition sorted_from_def:
  sorted_from f k 0 = T /\ sorted_from f k (SUC n) = (cap_at f k < cap_at f (k + 1) /\ sorted_from f (k + 1) n)
End

Definition caps_sorted_def:
  caps_sorted f count = sorted_from f 0 (count - 1)
End

(* The checks run in this order, and the C returns the same error. *)
Definition parse_def:
  parse l f =
    let len = LENGTH f in
    if len < header_bytes then Rejected Truncated else
    if le32 f 0 <> magic then Rejected BadMagic else
    if le32 f 4 <> version then Rejected BadVersion else
    let n = le64 f 8 ; m = le64 f 16 ; io = le64 f 24 ; c = le64 f 32 ; d = le64 f 40 ; ms = le64 f 48 in
    if l.max_code < n then Rejected TooLarge else
    if l.max_mem < m then Rejected TooLarge else
    if l.max_io < io then Rejected TooLarge else
    if l.max_caps < c then Rejected TooLarge else
    if m < d then Rejected BadData else
    let body = len - header_bytes in
    if body DIV 4 < c then Rejected BadLength else
    let rest = body - 4 * c in
    if rest DIV 8 < n then Rejected BadLength else
    if d <> rest - 8 * n then Rejected BadLength else
    if ~caps_sorted f c then Rejected BadCaps else
    (* A module the host does not offer is refused here, rather than trapping later. *)
    if (n2w ms && l.allow_modules) <> n2w ms then Rejected BadModules else
    Accepted <| i_code_len := n ; i_mem_size := m ; i_io_cap := io ; i_cap_count := c ; i_data_len := d ; i_modules := n2w ms |>
End

Definition code_off_def:
  code_off i = header_bytes + 4 * i.i_cap_count
End

Definition data_off_def:
  data_off i = code_off i + 8 * i.i_code_len
End

Definition requested_def:
  requested f i c <=> MEM c (caps_from f 0 i.i_cap_count)
End

Definition allowed_def:
  allowed (allow:word8 list) c <=> c < LENGTH allow /\ byte_at allow c <> 0w
End

(* All or nothing: a host that refuses one capability refuses the file, rather than starting a program that will trap when it reaches that
   call. *)
Definition grant_ok_def:
  grant_ok allow f i <=> EVERY (allowed allow) (caps_from f 0 i.i_cap_count)
End

Definition load_mem_def:
  load_mem f i x = if x < i.i_data_len then byte_at f (data_off i + x) else 0w
End

(* The program a file becomes. It holds what it requested and nothing else. *)
Definition loaded_prog_def:
  loaded_prog f i =
    <| code_byte := (\x. byte_at f (code_off i + x)) ; code_len := i.i_code_len ; mem_size := i.i_mem_size ;
       granted := requested f i ; io_cap := i.i_io_cap ; modules := i.i_modules |>
End

Definition loaded_state_def:
  loaded_state f i fuel = <| regs := (\r. 0w) ; vregs := (\r j. 0w) ; mem := load_mem f i ; pc := 0 ; fuel := fuel ; stat := Running |>
End

(* The inverse of parse. *)
Definition le32_bytes_def:
  le32_bytes (v:num) : word8 list = [n2w v; n2w (v DIV 256); n2w (v DIV 65536); n2w (v DIV 16777216)]
End

Definition le64_bytes_def:
  le64_bytes v = le32_bytes (v MOD 4294967296) ++ le32_bytes (v DIV 4294967296)
End

Definition serialize_def:
  serialize i caps code data =
    le32_bytes magic ++ le32_bytes version ++
    le64_bytes i.i_code_len ++ le64_bytes i.i_mem_size ++ le64_bytes i.i_io_cap ++
    le64_bytes i.i_cap_count ++ le64_bytes i.i_data_len ++ le64_bytes (w2n i.i_modules) ++
    FLAT (MAP le32_bytes caps) ++ code ++ data
End

(* ---- What an accepted file is ---- *)

Theorem le32_lt:
  le32 f at < 4294967296
Proof
  rw[le32_def] >> assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs[wordsTheory.dimword_def]
QED

Theorem le64_lt:
  le64 f at < 18446744073709551616
Proof
  rw[le64_def] >> qspecl_then [`f`, `at`] assume_tac (GEN_ALL le32_lt) >>
  qspecl_then [`f`, `at + 4`] assume_tac (GEN_ALL le32_lt) >> simp[]
QED

Theorem sorted_from_spec:
  !n f k. sorted_from f k n ==> !j. k <= j /\ j < k + n ==> cap_at f j < cap_at f (j + 1)
Proof
  Induct >> rw[sorted_from_def] >> Cases_on `j = k` >> gvs[] >> first_x_assum (qspecl_then [`f`, `k + 1`] mp_tac) >> simp[]
QED

Theorem parse_accepted:
  parse l f = Accepted i ==>
  i.i_code_len <= l.max_code /\ i.i_mem_size <= l.max_mem /\ i.i_io_cap <= l.max_io /\ i.i_cap_count <= l.max_caps /\
  i.i_data_len <= i.i_mem_size /\ LENGTH f = data_off i + i.i_data_len /\
  (!k. k + 1 < i.i_cap_count ==> cap_at f k < cap_at f (k + 1)) /\
  (i.i_modules && l.allow_modules) = i.i_modules
Proof
  simp[parse_def] >> rw[] >> gvs[data_off_def, code_off_def, header_bytes_def, arithmeticTheory.NOT_LESS, arithmeticTheory.X_LE_DIV] >>
  TRY (drule sorted_from_spec >> simp[caps_sorted_def] >> NO_TAC) >>
  fs[caps_sorted_def] >> drule sorted_from_spec >> simp[]
QED

Theorem magic_required:
  parse l f = Accepted i ==> le32 f 0 = magic /\ le32 f 4 = version
Proof
  simp[parse_def] >> rw[]
QED

(* ---- Capabilities ---- *)

Theorem grant_within_allowed:
  grant_ok allow f i /\ (loaded_prog f i).granted c ==> allowed allow c
Proof
  rw[grant_ok_def, loaded_prog_def, requested_def, listTheory.EVERY_MEM]
QED

Theorem grant_only_requested:
  ~requested f i c ==> ~(loaded_prog f i).granted c
Proof
  rw[loaded_prog_def]
QED

Theorem grant_refused:
  ~grant_ok allow f i ==> ?c. requested f i c /\ ~allowed allow c
Proof
  rw[grant_ok_def, requested_def, listTheory.EXISTS_MEM, listTheory.NOT_EVERY] >> metis_tac[]
QED

Theorem caps_from_lt:
  !n f k c. MEM c (caps_from f k n) ==> c < 4294967296
Proof
  Induct >> rw[caps_from_def, cap_at_def] >> metis_tac[le32_lt]
QED

Theorem requested_range:
  requested f i c ==> c < 4294967296
Proof
  rw[requested_def] >> metis_tac[caps_from_lt]
QED

(* ---- What the loaded program is ---- *)

Theorem loaded_code_exact:
  (loaded_prog f i).code_byte x = byte_at f (code_off i + x)
Proof
  rw[loaded_prog_def]
QED

Theorem loaded_mem_exact:
  (loaded_state f i fuel).mem x = if x < i.i_data_len then byte_at f (data_off i + x) else 0w
Proof
  rw[loaded_state_def, load_mem_def]
QED

Theorem loaded_modules:
  parse l f = Accepted i ==> ((loaded_prog f i).modules && l.allow_modules) = (loaded_prog f i).modules
Proof
  strip_tac >> drule parse_accepted >> rw[loaded_prog_def]
QED

Theorem loaded_sizes:
  (loaded_prog f i).code_len = i.i_code_len /\ (loaded_prog f i).mem_size = i.i_mem_size /\
  (loaded_prog f i).io_cap = i.i_io_cap
Proof
  rw[loaded_prog_def]
QED

(* The data fits in memory: an accepted file's initial contents are inside the block it asks for. *)
Theorem loaded_data_inside:
  parse l f = Accepted i /\ (loaded_state f i fuel).mem x <> 0w ==> x < (loaded_prog f i).mem_size
Proof
  rw[loaded_state_def, load_mem_def, loaded_prog_def] >> drule parse_accepted >> simp[]
QED

(* ---- Bytes and numbers ---- *)

Theorem digit_split[local]:
  !n k m. 0 < n /\ 0 < k ==> m MOD n + n * ((m DIV n) MOD k) = m MOD (n * k)
Proof
  rpt strip_tac >> simp[arithmeticTheory.DIV_MOD_MOD_DIV] >>
  `m MOD (n * k) MOD n = m MOD n` by simp[arithmeticTheory.MOD_MULT_MOD] >>
  qspec_then `n` mp_tac arithmeticTheory.DIVISION >> simp[] >> disch_then (qspec_then `m MOD (n * k)` mp_tac) >>
  fs[] >> simp[]
QED

Theorem le32_sum[local]:
  v MOD 256 + 256 * (v DIV 256 MOD 256) + 65536 * (v DIV 65536 MOD 256) + 16777216 * (v DIV 16777216 MOD 256) = v MOD 4294967296
Proof
  qspecl_then [`256`, `256`, `v`] mp_tac digit_split >> qspecl_then [`65536`, `256`, `v`] mp_tac digit_split >>
  qspecl_then [`16777216`, `256`, `v`] mp_tac digit_split >> simp_tac arith_ss [] >> rpt strip_tac >> ASM_REWRITE_TAC []
QED

Theorem byte_at_append:
  byte_at (a ++ b) k = if k < LENGTH a then byte_at a k else byte_at b (k - LENGTH a)
Proof
  rw[byte_at_def, rich_listTheory.EL_APPEND1, rich_listTheory.EL_APPEND2] >> gvs[]
QED

(* le32 reads four bytes, so two files with the same four bytes there give the same number. *)
Theorem le32_bytes_eq:
  (!j. j < 4 ==> byte_at f (at + j) = byte_at g (bt + j)) ==> le32 f at = le32 g bt
Proof
  rw[le32_def] >> first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >> simp[]
QED

Theorem le32_read:
  v < 4294967296 ==> le32 (le32_bytes v) 0 = v
Proof
  rw[le32_def, le32_bytes_def, byte_at_def, imm_of_bytes_def, wordsTheory.w2n_n2w] >>
  REWRITE_TAC [arithmeticTheory.ADD_ASSOC, le32_sum] >> simp[]
QED

val lt4 = DECIDE ``!j:num. j < 4 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3``;
val lt8 = DECIDE ``!j:num. j < 8 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7``;

Theorem le32_at:
  (!j. j < 4 ==> byte_at f (at + j) = byte_at (le32_bytes v) j) /\ v < 4294967296 ==> le32 f at = v
Proof
  strip_tac >> `le32 f at = le32 (le32_bytes v) 0` by (irule le32_bytes_eq >> simp[]) >> simp[le32_read]
QED

Theorem le64_read:
  v < 18446744073709551616 ==> le64 (le64_bytes v) 0 = v
Proof
  strip_tac >> simp[le64_def] >>
  `le32 (le64_bytes v) 0 = v MOD 4294967296` by
     (irule le32_at >> rw[] >> drule lt4 >> strip_tac >> gvs[le64_bytes_def, le32_bytes_def, byte_at_def]) >>
  `le32 (le64_bytes v) 4 = v DIV 4294967296` by
     (irule le32_at >> rw[arithmeticTheory.DIV_LT_X] >> drule lt4 >> strip_tac >> gvs[le64_bytes_def, le32_bytes_def, byte_at_def]) >>
  simp[] >> qspec_then `4294967296` mp_tac arithmeticTheory.DIVISION >> simp[] >>
  disch_then (qspec_then `v` mp_tac) >> simp[]
QED

Theorem le64_at:
  (!j. j < 8 ==> byte_at f (at + j) = byte_at (le64_bytes v) j) /\ v < 18446744073709551616 ==> le64 f at = v
Proof
  strip_tac >> simp[le64_def] >>
  `le32 f at = le32 (le64_bytes v) 0 /\ le32 f (at + 4) = le32 (le64_bytes v) 4` by
     (conj_tac >> irule le32_bytes_eq >> rw[] >> first_x_assum (qspec_then `j + 4` mp_tac) >> simp[]) >>
  simp[] >> `le64 (le64_bytes v) 0 = v` by simp[le64_read] >> fs[le64_def]
QED

Theorem digit_mod[local]:
  r < 256 ==> (r + 256 * q) MOD 256 = r
Proof
  strip_tac >> `r + 256 * q = q * 256 + r` by simp[] >> pop_assum SUBST1_TAC >> simp[arithmeticTheory.MOD_MULT]
QED

Theorem digit_div[local]:
  r < 256 ==> (r + 256 * q) DIV 256 = q
Proof
  strip_tac >> `r + 256 * q = q * 256 + r` by simp[] >> pop_assum SUBST1_TAC >>
  simp[arithmeticTheory.ADD_DIV_ADD_DIV, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

(* Four bytes read as a number and written out again are the same four bytes. *)
Theorem digits4[local]:
  b0 < 256 /\ b1 < 256 /\ b2 < 256 /\ b3 < 256 ==>
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 < 4294967296 /\
  (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) MOD 256 = b0 /\
  ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) DIV 256) MOD 256 = b1 /\
  ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) DIV 65536) MOD 256 = b2 /\
  ((b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) DIV 16777216) MOD 256 = b3
Proof
  strip_tac >>
  `b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 = b0 + 256 * (b1 + 256 * (b2 + 256 * b3))` by simp[] >>
  pop_assum SUBST1_TAC >>
  `!x. x DIV 65536 = (x DIV 256) DIV 256 /\ x DIV 16777216 = ((x DIV 256) DIV 256) DIV 256` by
     simp[arithmeticTheory.DIV_DIV_DIV_MULT] >>
  asm_rewrite_tac[] >> simp[digit_mod, digit_div]
QED

Theorem w2n_byte[local]:
  w2n (b:word8) < 256
Proof
  assume_tac (INST_TYPE [alpha |-> ``:8``] wordsTheory.w2n_lt) >> fs[wordsTheory.dimword_def]
QED

Theorem byte_n2w[local]:
  (n2w (x : num) : word8) = n2w (x MOD 256)
Proof
  simp[wordsTheory.n2w_mod |> INST_TYPE [alpha |-> ``:8``] |> SIMP_RULE (srw_ss()) [wordsTheory.dimword_def] |> GSYM]
QED

Theorem bytes4[local]:
  !c0 c1 c2 c3 : word8.
    w2n c0 + 256 * w2n c1 + 65536 * w2n c2 + 16777216 * w2n c3 < 4294967296 /\
    (n2w (w2n c0 + 256 * w2n c1 + 65536 * w2n c2 + 16777216 * w2n c3) : word8) = c0 /\
    (n2w ((w2n c0 + 256 * w2n c1 + 65536 * w2n c2 + 16777216 * w2n c3) DIV 256) : word8) = c1 /\
    (n2w ((w2n c0 + 256 * w2n c1 + 65536 * w2n c2 + 16777216 * w2n c3) DIV 65536) : word8) = c2 /\
    (n2w ((w2n c0 + 256 * w2n c1 + 65536 * w2n c2 + 16777216 * w2n c3) DIV 16777216) : word8) = c3
Proof
  rpt gen_tac >>
  qspecl_then [`w2n c0`, `w2n c1`, `w2n c2`, `w2n c3`] mp_tac (Q.GENL [`b0`, `b1`, `b2`, `b3`] digits4) >>
  simp[w2n_byte] >> strip_tac >> ONCE_REWRITE_TAC [byte_n2w] >> asm_rewrite_tac[] >> simp[w2n_byte, arithmeticTheory.LESS_MOD]
QED

(* A number read from four bytes, written out again, is those four bytes. *)
Theorem le32_bytes_of:
  j < 4 ==> byte_at (le32_bytes (le32 f at)) j = byte_at f (at + j)
Proof
  strip_tac >>
  qspecl_then [`byte_at f at`, `byte_at f (at + 1)`, `byte_at f (at + 2)`, `byte_at f (at + 3)`] strip_assume_tac bytes4 >>
  `le32 f at = w2n (byte_at f at) + 256 * w2n (byte_at f (at + 1)) + 65536 * w2n (byte_at f (at + 2)) +
               16777216 * w2n (byte_at f (at + 3))` by
     (rewrite_tac [le32_def, imm_of_bytes_def] >> simp_tac std_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32] >>
      fs[]) >>
  pop_assum SUBST1_TAC >> drule lt4 >> strip_tac >> rw[le32_bytes_def, byte_at_def] >> asm_rewrite_tac[]
QED

Theorem half_split[local]:
  x < 4294967296 ==> (x + 4294967296 * y) MOD 4294967296 = x /\ (x + 4294967296 * y) DIV 4294967296 = y
Proof
  strip_tac >> `x + 4294967296 * y = y * 4294967296 + x` by simp[] >> pop_assum SUBST1_TAC >>
  simp[arithmeticTheory.MOD_MULT, arithmeticTheory.ADD_DIV_ADD_DIV, arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem le64_bytes_of:
  j < 8 ==> byte_at (le64_bytes (le64 f at)) j = byte_at f (at + j)
Proof
  strip_tac >> qspecl_then [`f`, `at`] assume_tac (Q.GENL [`f`, `at`] le32_lt) >>
  simp[le64_def, le64_bytes_def, half_split] >> simp[byte_at_append] >>
  `LENGTH (le32_bytes (le32 f at)) = 4` by simp[le32_bytes_def] >> simp[] >> rw[le32_bytes_of] >>
  `j - 4 < 4` by simp[] >> simp[le32_bytes_of]
QED

(* ---- Serializing and parsing are inverses ---- *)

Theorem le32_bytes_len[simp]:
  LENGTH (le32_bytes v) = 4
Proof
  simp[le32_bytes_def]
QED

Theorem le64_bytes_len[simp]:
  LENGTH (le64_bytes v) = 8
Proof
  simp[le64_bytes_def]
QED

Theorem flat_caps_len[simp]:
  !caps. LENGTH (FLAT (MAP le32_bytes caps)) = 4 * LENGTH caps
Proof
  Induct >> simp[]
QED

Theorem flat_caps_byte:
  !caps k j t. k < LENGTH caps /\ j < 4 ==> byte_at (FLAT (MAP le32_bytes caps) ++ t) (4 * k + j) = byte_at (le32_bytes (EL k caps)) j
Proof
  Induct >> rw[] >> simp[byte_at_append] >> Cases_on `k` >> gvs[] >>
  first_x_assum (qspecl_then [`n`, `j`, `t`] mp_tac) >> simp[byte_at_append, arithmeticTheory.MULT_SUC]
QED

Theorem caps_from_el:
  !n f k. LENGTH (caps_from f k n) = n /\ !j. j < n ==> EL j (caps_from f k n) = cap_at f (k + j)
Proof
  Induct >> rw[caps_from_def] >> Cases_on `j` >> gvs[arithmeticTheory.ADD1] >> simp[]
QED

Theorem sorted_from_intro:
  !n f k. (!j. j < n ==> cap_at f (k + j) < cap_at f (k + j + 1)) ==> sorted_from f k n
Proof
  Induct >> rw[sorted_from_def]
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum irule >> rw[] >> first_x_assum (qspec_then `j + 1` mp_tac) >> simp[]
QED

Theorem serialize_cap:
  k < LENGTH caps /\ EVERY (\c. c < 4294967296) caps ==> cap_at (serialize i caps code data) k = EL k caps
Proof
  strip_tac >> simp[cap_at_def] >> irule le32_at >> conj_tac
  >- (rw[] >> simp[serialize_def, byte_at_append, header_bytes_def] >>
      qspecl_then [`caps`, `k`, `j`, `[]`] mp_tac flat_caps_byte >> simp[]) >>
  fs[listTheory.EVERY_EL]
QED

Theorem serialize_header:
  le32 (serialize i caps code data) 0 = magic /\ le32 (serialize i caps code data) 4 = version /\
  (i.i_code_len < 18446744073709551616 ==> le64 (serialize i caps code data) 8 = i.i_code_len) /\
  (i.i_mem_size < 18446744073709551616 ==> le64 (serialize i caps code data) 16 = i.i_mem_size) /\
  (i.i_io_cap < 18446744073709551616 ==> le64 (serialize i caps code data) 24 = i.i_io_cap) /\
  (i.i_cap_count < 18446744073709551616 ==> le64 (serialize i caps code data) 32 = i.i_cap_count) /\
  (i.i_data_len < 18446744073709551616 ==> le64 (serialize i caps code data) 40 = i.i_data_len) /\
  le64 (serialize i caps code data) 48 = w2n i.i_modules
Proof
  rpt conj_tac >> rpt strip_tac >>
  TRY (irule le32_at >> simp[magic_def, version_def] >> rw[] >> simp[serialize_def, byte_at_append, magic_def, version_def] >> NO_TAC) >>
  irule le64_at >> rw[] >> simp[serialize_def, byte_at_append] >>
  assume_tac (INST_TYPE [alpha |-> ``:64``] wordsTheory.w2n_lt) >> fs[wordsTheory.dimword_def]
QED

Theorem serialize_length:
  LENGTH (serialize i caps code data) = 56 + 4 * LENGTH caps + LENGTH code + LENGTH data
Proof
  simp[serialize_def]
QED

(* Writing any well-formed image and reading it back gives the same image, and the same capabilities. *)
Theorem parse_serialize:
  LENGTH code = 8 * i.i_code_len /\ i.i_cap_count = LENGTH caps /\ i.i_data_len = LENGTH data /\
  i.i_code_len <= l.max_code /\ i.i_code_len < 18446744073709551616 /\
  i.i_mem_size <= l.max_mem /\ i.i_mem_size < 18446744073709551616 /\
  i.i_io_cap <= l.max_io /\ i.i_io_cap < 18446744073709551616 /\
  LENGTH caps <= l.max_caps /\ LENGTH caps < 18446744073709551616 /\ LENGTH data <= i.i_mem_size /\
  EVERY (\c. c < 4294967296) caps /\ SORTED $< caps /\ (i.i_modules && l.allow_modules) = i.i_modules ==>
  parse l (serialize i caps code data) = Accepted i /\ caps_from (serialize i caps code data) 0 (LENGTH caps) = caps
Proof
  strip_tac >> reverse conj_tac
  >- (irule listTheory.LIST_EQ >> simp[caps_from_el] >> rw[] >> simp[caps_from_el, serialize_cap]) >>
  `i.i_data_len < 18446744073709551616` by simp[] >>
  qspecl_then [`i`, `caps`, `code`, `data`] strip_assume_tac (Q.GENL [`i`, `caps`, `code`, `data`] serialize_header) >>
  `caps_sorted (serialize i caps code data) (LENGTH caps)` by
     (simp[caps_sorted_def] >> irule sorted_from_intro >> rw[] >> simp[serialize_cap] >>
      drule (iffLR sortingTheory.SORTED_EL_SUC) >> disch_then (qspec_then `j` mp_tac) >> simp[arithmeticTheory.ADD1]) >>
  `LENGTH caps <= (LENGTH data + (4 * LENGTH caps + 8 * i.i_code_len)) DIV 4` by simp[arithmeticTheory.X_LE_DIV] >>
  `i.i_code_len <= (LENGTH data + 8 * i.i_code_len) DIV 8` by simp[arithmeticTheory.X_LE_DIV] >>
  rfs[parse_def, serialize_length, header_bytes_def, arithmeticTheory.NOT_LESS] >>
  simp[DB.fetch "-" "image_component_equality"]
QED

Definition code_of_def:
  code_of f i = TAKE (8 * i.i_code_len) (DROP (code_off i) f)
End

Definition data_of_def:
  data_of f i = DROP (data_off i) f
End

Theorem parse_fields:
  parse l f = Accepted i ==>
  le32 f 0 = magic /\ le32 f 4 = version /\ i.i_code_len = le64 f 8 /\ i.i_mem_size = le64 f 16 /\ i.i_io_cap = le64 f 24 /\
  i.i_cap_count = le64 f 32 /\ i.i_data_len = le64 f 40 /\ w2n i.i_modules = le64 f 48
Proof
  simp[parse_def] >> rw[] >> simp[] >> simp[wordsTheory.w2n_n2w, wordsTheory.dimword_64, le64_lt, arithmeticTheory.LESS_MOD]
QED

(* The header of serialize is the header of the file it was parsed from: 56 bytes, one at a time. *)
val header_one = (simp[serialize_def, byte_at_append] >>
           qpat_x_assum `le32 f 0 = _` (fn th => rewrite_tac [GSYM th] >> assume_tac th) >>
           qpat_x_assum `le32 f 4 = _` (fn th => rewrite_tac [GSYM th] >> assume_tac th) >>
           qpat_x_assum `w2n _ = _` (fn th => rewrite_tac [th] >> assume_tac th) >>
           simp[le32_bytes_of, le64_bytes_of]);

Theorem header_bytes_same:
  parse l f = Accepted i ==> !caps code data x. x < 56 ==> byte_at (serialize i caps code data) x = byte_at f x
Proof
  strip_tac >> ntac 3 gen_tac >> drule parse_fields >> strip_tac >> asm_rewrite_tac [] >>
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV (SIMP_CONV bool_ss [])) >> conj_tac >- header_one) >> simp[]
QED

Theorem caps_bytes_same:
  !f i k j code data. k < i.i_cap_count /\ j < 4 ==>
    byte_at (serialize i (caps_from f 0 i.i_cap_count) code data) (56 + 4 * k + j) = byte_at f (56 + 4 * k + j)
Proof
  rpt strip_tac >> simp[serialize_def, byte_at_append, caps_from_el] >>
  qspecl_then [`caps_from f 0 i.i_cap_count`, `k`, `j`, `[]`] mp_tac flat_caps_byte >> simp[caps_from_el] >>
  disch_then kall_tac >> simp[cap_at_def, header_bytes_def, le32_bytes_of]
QED

(* Every accepted file is exactly the serialization of what was parsed from it, so nothing in a file is ignored. *)
Theorem serialize_parse:
  parse l f = Accepted i ==> f = serialize i (caps_from f 0 i.i_cap_count) (code_of f i) (data_of f i)
Proof
  strip_tac >> drule parse_accepted >> strip_tac >> drule header_bytes_same >> strip_tac >>
  irule listTheory.LIST_EQ >> reverse conj_tac
  >- (simp[serialize_length, caps_from_el, code_of_def, data_of_def, data_off_def, code_off_def, header_bytes_def] >>
      fs[data_off_def, code_off_def, header_bytes_def]) >>
  rw[] >> `byte_at f x = byte_at (serialize i (caps_from f 0 i.i_cap_count) (code_of f i) (data_of f i)) x` suffices_by
     (simp[byte_at_def] >> rw[] >> gvs[serialize_length, caps_from_el, code_of_def, data_of_def, data_off_def, code_off_def,
                                     header_bytes_def]) >>
  Cases_on `x < 56` >- (first_x_assum (qspecl_then [`caps_from f 0 i.i_cap_count`, `code_of f i`, `data_of f i`, `x`] mp_tac) >> simp[]) >>
  Cases_on `x < 56 + 4 * i.i_cap_count`
  >- (`?k j. k < i.i_cap_count /\ j < 4 /\ x = 56 + 4 * k + j` by
        (qexistsl_tac [`(x - 56) DIV 4`, `(x - 56) MOD 4`] >> simp[arithmeticTheory.DIV_LT_X] >>
         qspec_then `4` mp_tac arithmeticTheory.DIVISION >> simp[] >> disch_then (qspec_then `x - 56` mp_tac) >> simp[]) >>
      qpat_x_assum `x = _` SUBST1_TAC >>
      qspecl_then [`f`, `i`, `k`, `j`, `code_of f i`, `data_of f i`] mp_tac caps_bytes_same >> simp[]) >>
  simp[serialize_def, byte_at_append, caps_from_el, code_of_def, data_of_def] >>
  fs[data_off_def, code_off_def, header_bytes_def] >> rw[] >>
  simp[byte_at_def, listTheory.EL_TAKE, listTheory.EL_DROP, listTheory.LENGTH_TAKE, listTheory.LENGTH_DROP] >> rw[] >> gvs[]
QED

(* ================================================================================================================
   Version 2: the region section, for reverse{}'s decrypting runtime (docs/design/reverse-runtime.md).

   This is a parallel path. Every definition and theorem above, for version-1 files, is untouched, so every proof that
   depends on them carries over unchanged; this is what keeps the change additive. A version-2 file has a 72-byte header
   with two extra le64 fields (a region count and a key-slot count), then the capability table, a region section, a key
   table, the code and the data. A version-1 file is a version-2 file with no regions: run with region_count 0 it behaves
   exactly as before (the VM theorems in hol/vm state and prove that).

   The region section and key table are new inputs to the VM; nothing here decrypts. This theory only says which version-2
   files are well formed, and where each section sits. ================================================================ *)

Definition version2_def:
  version2 = 2n
End

Definition header2_bytes_def:
  header2_bytes = 72n
End

Definition region_bytes_def:
  region_bytes = 48n
End

Definition key_bytes_def:
  key_bytes = 24n
End

(* The capability table starts at 72, not 56. *)
Definition cap_at2_def:
  cap_at2 f k = le32 f (header2_bytes + 4 * k)
End

Definition sorted_from2_def:
  sorted_from2 f k 0 = T /\ sorted_from2 f k (SUC n) = (cap_at2 f k < cap_at2 f (k + 1) /\ sorted_from2 f (k + 1) n)
End

Definition caps_sorted2_def:
  caps_sorted2 f count = sorted_from2 f 0 (count - 1)
End

(* Where each section sits in a version-2 file, from the parsed image and the two counts. *)
Definition region_off2_def:
  region_off2 i = header2_bytes + 4 * i.i_cap_count
End

Definition key_off2_def:
  key_off2 i rc = region_off2 i + region_bytes * rc
End

Definition code_off2_def:
  code_off2 i rc kc = key_off2 i rc + key_bytes * kc
End

Definition data_off2_def:
  data_off2 i rc kc = code_off2 i rc kc + 8 * i.i_code_len
End

(* A region entry, 48 bytes at ro + 48*i: start, end (one past), key_slot, a 16-byte tag, a zero reserved word. *)
Definition region_start_def:
  region_start f ro i = le64 f (ro + region_bytes * i)
End

Definition region_end_def:
  region_end f ro i = le64 f (ro + region_bytes * i + 8)
End

Definition region_slot_def:
  region_slot f ro i = le64 f (ro + region_bytes * i + 16)
End

Definition region_tag_def:
  region_tag f ro i j = byte_at f (ro + region_bytes * i + 24 + j)
End

Definition region_reserved_def:
  region_reserved f ro i = le64 f (ro + region_bytes * i + 40)
End

(* A key entry, 24 bytes at ko + 24*i: the provider (a capability number), and the offset and length of its argument in data. *)
Definition key_provider_def:
  key_provider f ko i = le64 f (ko + key_bytes * i)
End

Definition key_arg_off_def:
  key_arg_off f ko i = le64 f (ko + key_bytes * i + 8)
End

Definition key_arg_len_def:
  key_arg_len f ko i = le64 f (ko + key_bytes * i + 16)
End

(* The regions, from index k, are sorted and non-overlapping (prev is the end of the one before, 0 at the start), each
   non-empty, inside the code of n instructions, with a key slot that exists and a zero reserved field. *)
Definition regions_ok_from_def:
  regions_ok_from f ro prev k 0 n kc = T /\
  regions_ok_from f ro prev k (SUC r) n kc =
    (region_reserved f ro k = 0 /\ prev <= region_start f ro k /\
     region_start f ro k < region_end f ro k /\ region_end f ro k <= n /\ region_slot f ro k < kc /\
     regions_ok_from f ro (region_end f ro k) (k + 1) r n kc)
End

(* Each key's argument lies inside the data of d bytes. *)
Definition keys_ok_from_def:
  keys_ok_from f ko k 0 d = T /\
  keys_ok_from f ko k (SUC r) d =
    (key_arg_off f ko k <= d /\ key_arg_len f ko k <= d - key_arg_off f ko k /\ keys_ok_from f ko (k + 1) r d)
End

Definition regions_ok_def:
  regions_ok f ro rc ko kc n d <=> regions_ok_from f ro 0 0 rc n kc /\ keys_ok_from f ko 0 kc d
End

Datatype: parsed2 = Bad2 file_error | BadRegions2 | Ok2 image num num
End

(* The checks run in this order; tools/nf_file.c returns the same error, and 10 for BadRegions2. *)
Definition parse2_def:
  parse2 l f =
    let len = LENGTH f in
    if len < header2_bytes then Bad2 Truncated else
    if le32 f 0 <> magic then Bad2 BadMagic else
    if le32 f 4 <> version2 then Bad2 BadVersion else
    let n = le64 f 8 ; m = le64 f 16 ; io = le64 f 24 ; c = le64 f 32 ; d = le64 f 40 ; ms = le64 f 48 ;
        rc = le64 f 56 ; kc = le64 f 64 in
    if l.max_code < n then Bad2 TooLarge else
    if l.max_mem < m then Bad2 TooLarge else
    if l.max_io < io then Bad2 TooLarge else
    if l.max_caps < c then Bad2 TooLarge else
    if m < d then Bad2 BadData else
    let body = len - header2_bytes in
    if body DIV 4 < c then Bad2 BadLength else
    let r1 = body - 4 * c in
    if r1 DIV region_bytes < rc then Bad2 BadLength else
    let r2 = r1 - region_bytes * rc in
    if r2 DIV key_bytes < kc then Bad2 BadLength else
    let r3 = r2 - key_bytes * kc in
    if r3 DIV 8 < n then Bad2 BadLength else
    if d <> r3 - 8 * n then Bad2 BadLength else
    if ~caps_sorted2 f c then Bad2 BadCaps else
    if (n2w ms && l.allow_modules) <> n2w ms then Bad2 BadModules else
    let img = <| i_code_len := n ; i_mem_size := m ; i_io_cap := io ; i_cap_count := c ; i_data_len := d ;
                 i_modules := n2w ms |> in
    if ~regions_ok f (region_off2 img) rc (key_off2 img rc) kc n d then BadRegions2 else
    Ok2 img rc kc
End

Theorem sorted_from2_spec:
  !n f k. sorted_from2 f k n ==> !j. k <= j /\ j < k + n ==> cap_at2 f j < cap_at2 f (j + 1)
Proof
  Induct >> rw[sorted_from2_def] >> Cases_on `j = k` >> gvs[] >> first_x_assum (qspecl_then [`f`, `k + 1`] mp_tac) >> simp[]
QED

Theorem parse2_version:
  parse2 l f = Ok2 i rc kc ==> le32 f 0 = magic /\ le32 f 4 = version2
Proof
  simp[parse2_def] >> rw[]
QED

(* What an accepted version-2 file guarantees: the sizes are within the limits, the file is exactly the sections, the
   capabilities are strictly increasing, the modules are offered, and the region section is well formed. *)
Theorem parse2_accepted:
  parse2 l f = Ok2 i rc kc ==>
  i.i_code_len <= l.max_code /\ i.i_mem_size <= l.max_mem /\ i.i_io_cap <= l.max_io /\ i.i_cap_count <= l.max_caps /\
  i.i_data_len <= i.i_mem_size /\ LENGTH f = data_off2 i rc kc + i.i_data_len /\
  (!k. k + 1 < i.i_cap_count ==> cap_at2 f k < cap_at2 f (k + 1)) /\
  (i.i_modules && l.allow_modules) = i.i_modules /\
  regions_ok f (region_off2 i) rc (key_off2 i rc) kc i.i_code_len i.i_data_len
Proof
  simp[parse2_def] >> rw[] >>
  gvs[data_off2_def, code_off2_def, key_off2_def, region_off2_def, header2_bytes_def, region_bytes_def, key_bytes_def,
      arithmeticTheory.NOT_LESS, arithmeticTheory.X_LE_DIV] >>
  TRY (fs[caps_sorted2_def] >> drule sorted_from2_spec >> simp[] >> NO_TAC)
QED

