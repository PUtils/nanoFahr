(* fgtr, the translator FahrGPU's host runs on a kernel the first time it is dispatched: a kernel's words to MSL's text or SPIR-V's
   words, by the proved lowering and the proved printer or encoder. Its input is little-endian words: the language (0 MSL, 1 SPIR-V),
   1 for the GPU's own float addition, subtraction and multiplication where exact (lower_kh T) or 0 for the integer code (lower_kh F),
   the number of buffers the dispatch binds, the workgroup size, then the kernel's words as gpu.load takes them. Its output is a word,
   how many bounds the kernel reads, then the code. fgtr_thm: what it writes is what dec_kernel, lower_kh and msl_k with pkernel, or
   spv_k with spv_enc, give. *)
Theory fgtr
Ancestors
  gpuChannel gpuLower gpuMslProof gpuSpirvBin mlstring

(* Words from bytes, four at a time, low byte first; a short tail is dropped. *)
Definition le_words_def:
  le_words (a :: b :: c :: d :: rest) =
    (n2w (ORD a + 256 * ORD b + 65536 * ORD c + 16777216 * ORD d) : word32) :: le_words rest /\
  le_words _ = []
End

Definition word_chars_def:
  word_chars (w : word32) =
    [CHR (w2n w MOD 256); CHR ((w2n w DIV 256) MOD 256); CHR ((w2n w DIV 65536) MOD 256); CHR ((w2n w DIV 16777216) MOD 256)]
End

(* How many bounds a kernel reads: one past the highest a loop names. *)
Definition kb_def:
  kb (Loop r k s) = MAX (k + 1) (kb s) /\
  kb (Seq a b) = MAX (kb a) (kb b) /\
  kb (If e a b) = MAX (kb a) (kb b) /\
  kb _ = 0
End

Definition fgtr_def:
  fgtr (s : mlstring) : (mlstring, mlstring) sum =
    case le_words (explode s) of
      lang :: hw :: nb :: gs :: ws =>
        (case dec_kernel ws of
           NONE => INL (strlit "fgtr: these words are not a FahrGPU kernel\n")
         | SOME k =>
             if 65536 < kb k.body then INL (strlit "fgtr: the kernel reads more than 65536 bounds\n") else
             case lower_kh (hw <> 0w) k (w2n nb) of
               NONE => INL (strlit "fgtr: the lowering refused the kernel\n")
             | SOME lk =>
                 if lang = 0w then INR (implode (word_chars (n2w (kb k.body)) ++ pkernel (msl_k lk (w2n nb))))
                 else if lang = 1w then
                   (case spv_k lk (w2n nb) of
                      NONE => INL (strlit "fgtr: the SPIR-V backend refused the kernel\n")
                    | SOME sm =>
                        case spv_enc sm of
                          NONE => INL (strlit "fgtr: the SPIR-V encoder refused the kernel\n")
                        | SOME code => INR (implode (word_chars (n2w (kb k.body)) ++ FLAT (MAP word_chars code))))
                 else INL (strlit "fgtr: this language is not built in\n"))
    | _ => INL (strlit "fgtr: the input is shorter than its four words\n")
End

Theorem fgtr_thm:
  fgtr s = INR out ==>
  ?lang hw nb gs ws k lk.
    le_words (explode s) = lang :: hw :: nb :: gs :: ws /\ dec_kernel ws = SOME k /\ kb k.body <= 65536 /\
    lower_kh (hw <> 0w) k (w2n nb) = SOME lk /\
    (lang = 0w /\ explode out = word_chars (n2w (kb k.body)) ++ pkernel (msl_k lk (w2n nb)) \/
     lang = 1w /\ ?sm code. spv_k lk (w2n nb) = SOME sm /\ spv_enc sm = SOME code /\
                            explode out = word_chars (n2w (kb k.body)) ++ FLAT (MAP word_chars code))
Proof
  strip_tac >> gvs[fgtr_def, AllCaseEqs()]
QED
