(*
  CakeML's OpenTheory article reader, $(CAKEMLDIR)/examples/opentheory/readerProgScript.sml, with one change: an article named
  on the command line is read a line at a time, each line's commands checked before the next is read, instead of all of it
  first. The original holds every token of its input in memory before checking any; certificates are streams of tens of
  millions of lines.

  The program is still proved to do what the HOL function reader_main says (reader_semantics below, as in the original), so
  reader_sound, proved of reader_main in readerSoundness, holds of this program as it does of the original. What is new is
  read_file's proof: that checking line by line, readLines1 over each line in turn, is readLines over all the lines
  (readLines_FLAT), and that the file is closed again whichever way the checking ends.
*)
Theory readerStreamProg
Ancestors
  ml_monadBase cfMonad holKernel holKernelProof ml_hol_kernelProg
  ml_hol_kernel_funsProg reader readerProof pretty
  reader_commonProg reader_init basis_ffi fsFFIProps
Libs
  preamble basis ml_monad_translatorLib cfMonadLib

val _ = m_translation_extends "reader_commonProg"

(* -------------------------------------------------------------------------
 * Checking a list of commands, without the line count at the end
 * ------------------------------------------------------------------------- *)

Definition readLines1_def:
  readLines1 s lls =
    case lls of
      []    => return s
    | l::ls =>
        do
          s <- handle_Failure
                 (readLine s l)
                 (λe. raise_Failure (line_Fail s e));
          readLines1 (next_line s) ls
        od
End

Theorem st_ex_bind_assoc[local]:
  ∀m f g. st_ex_bind (st_ex_bind m f) g = st_ex_bind m (λx. st_ex_bind (f x) g)
Proof
  rw [FUN_EQ_THM, st_ex_bind_def] \\ rpt (CASE_TAC \\ gvs [])
QED

Theorem st_ex_bind_return[local]:
  ∀x f. st_ex_bind (st_ex_return x) f = f x
Proof
  rw [FUN_EQ_THM, st_ex_bind_def, st_ex_return_def]
QED

Theorem readLines1_nil[local]:
  readLines1 s [] = return s
Proof
  simp [Once readLines1_def]
QED

Theorem readLines1_cons[local]:
  readLines1 s (h::t) =
    do s1 <- handle_Failure (readLine s h) (λe. raise_Failure (line_Fail s e)); readLines1 (next_line s1) t od
Proof
  simp [Once readLines1_def]
QED

Theorem readLines_nil[local]:
  readLines s [] = return (s, lines_read s)
Proof
  simp [Once readLines_def]
QED

Theorem readLines_cons[local]:
  readLines s (h::t) =
    do s1 <- handle_Failure (readLine s h) (λe. raise_Failure (line_Fail s e)); readLines (next_line s1) t od
Proof
  simp [Once readLines_def]
QED

Theorem readLines_readLines1:
  ∀ls s. readLines s ls = do s' <- readLines1 s ls; return (s', lines_read s') od
Proof
  Induct \\ rw [readLines_nil, readLines1_nil, readLines_cons, readLines1_cons, st_ex_bind_assoc, st_ex_bind_return]
QED

Theorem readLines1_APPEND:
  ∀xs s ys. readLines1 s (xs ++ ys) = do s' <- readLines1 s xs; readLines1 s' ys od
Proof
  Induct \\ rw [readLines1_nil, readLines1_cons, st_ex_bind_assoc, st_ex_bind_return]
QED

Theorem readLines1_not_clash[simp]:
  ∀ls s refs tm refs'. readLines1 s ls refs ≠ (M_failure (Clash tm), refs')
Proof
  Induct
  \\ rw [Once readLines1_def, st_ex_bind_def, st_ex_return_def, handle_Failure_def, raise_Failure_def]
  \\ rpt (CASE_TAC \\ gvs []) \\ gvs [readLine_not_clash]
QED

(* -------------------------------------------------------------------------
 * Translation
 * ------------------------------------------------------------------------- *)

val r = translate is_newline_def;
val r = m_translate readLines1_def;
Theorem readLines1_spec = mk_app_of_ArrowP (theorem "readlines1_v_thm");

(* The original's reading of standard input, unchanged. *)
Quote add_cakeml:
  fun read_from inp =
    case TextIO.inputAllTokensFrom #"\n" inp is_newline tokenize of
      None =>
        (* Can only happen if the input is a file *)
        TextIO.output TextIO.stdErr (msg_bad_name (Option.valOf inp))
    | Some ls =>
        let
          val st = fst (readlines init_state (List.concat ls))
        in
          print_app_list (msg_success st (Kernel.context ()))
        end
        handle Failure e => TextIO.output TextIO.stdErr e;
End

(* The change: a file, a line at a time. *)
Quote add_cakeml:
  fun read_loop is st =
    case TextIO.inputLineTokens #"\n" is is_newline tokenize of
      None => st
    | Some ls => read_loop is (readlines1 st ls);
End

Quote add_cakeml:
  fun read_file fname =
    (let
       val is = TextIO.openIn fname
     in
       (let
          val st = read_loop is init_state handle e => (TextIO.closeIn is; raise e)
          val u = TextIO.closeIn is
        in
          print_app_list (msg_success st (Kernel.context ()))
        end)
       handle Failure e => TextIO.output TextIO.stdErr e
     end)
    handle TextIO.BadFileName => TextIO.output TextIO.stdErr (msg_bad_name fname);
End

Quote add_cakeml:
  fun reader_main u =
    let
      val _ = init_reader ()
    in
      case CommandLine.arguments () of
        [] => read_from None
      | [file] => read_file file
      | _ => TextIO.output TextIO.stdErr msg_usage
      end
End

(* -------------------------------------------------------------------------
 * Proofs
 * ------------------------------------------------------------------------- *)

Theorem POSTve_POSTv[local]:
  ∀Q. POSTve Q (λx. SEP_F) = $POSTv Q
Proof
  rw [SEP_CLAUSES, POSTv_def, POSTve_def]
QED

Theorem context_spec =
  context_spec
  |> Q.SPEC ‘()’
  |> SIMP_RULE (srw_ss())
    [context_def, get_the_context_def, SEP_CLAUSES, POSTve_POSTv];

val is_newline_v_thm = theorem "is_newline_v_thm";

val inputLineTokens_specialized =
  inputLineTokens_spec_lines
  |> Q.GEN ‘f’ |> Q.SPEC ‘is_newline’
  |> Q.GEN ‘fv’ |> Q.SPEC ‘is_newline_v’
  |> Q.GEN ‘g’ |> Q.ISPEC ‘tokenize’
  |> Q.GEN ‘gv’ |> Q.ISPEC ‘tokenize_v’
  |> Q.GEN ‘a’ |> Q.ISPEC ‘READER_COMMAND_TYPE’
  |> Q.GEN ‘c0’ |> Q.SPEC ‘#"\n"’
  |> SIMP_RULE std_ss [is_newline_v_thm, tokenize_v_thm, is_newline_def];

Definition toks_def:
  toks lines = FLAT (MAP (MAP tokenize ∘ tokens is_newline) lines)
End

Theorem read_loop_spec:
  ∀lines st stv fs refs.
    READER_STATE_TYPE st stv ⇒
    app (p: 'ffi ffi_proj) read_loop_v [isv; stv]
      (STDIO fs * INSTREAM_LINES #"\n" fd isv lines fs * HOL_STORE refs)
      (POSTve
        (λv. SEP_EXISTS k refs' s.
               STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv [] (forwardFD fs fd k) *
               HOL_STORE refs' *
               &(readLines1 st (toks lines) refs = (M_success s, refs') ∧ READER_STATE_TYPE s v))
        (λe. SEP_EXISTS k lines' refs' x.
               STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv lines' (forwardFD fs fd k) *
               HOL_STORE refs' *
               &(readLines1 st (toks lines) refs = (M_failure x, refs') ∧ HOL_EXN_TYPE x e)))
Proof
  Induct
  \\ rpt strip_tac
  \\ xcf "read_loop" (get_ml_prog_state ())
  >-
   (xlet ‘POSTv v. SEP_EXISTS k.
            STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv [] (forwardFD fs fd k) *
            HOL_STORE refs * &OPTION_TYPE (LIST_TYPE READER_COMMAND_TYPE) NONE v’
    >- (xapp_spec inputLineTokens_specialized \\ simp [CHAR_def]
        \\ qexistsl [‘HOL_STORE refs’, ‘[]’, ‘fs’, ‘fd’] \\ xsimpl
        \\ rpt strip_tac \\ qexists ‘x’ \\ xsimpl)
    \\ gvs [OPTION_TYPE_def]
    \\ xmatch \\ xvar \\ xsimpl
    \\ simp [toks_def, readLines1_nil, st_ex_return_def]
    \\ qexists ‘k’ \\ xsimpl)
  \\ xlet ‘POSTv v. SEP_EXISTS k.
          STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k) *
          HOL_STORE refs *
          &OPTION_TYPE (LIST_TYPE READER_COMMAND_TYPE) (SOME (MAP tokenize (tokens is_newline h))) v’
  >- (xapp_spec inputLineTokens_specialized \\ simp [CHAR_def]
      \\ qexistsl [‘HOL_STORE refs’, ‘h::lines’, ‘fs’, ‘fd’] \\ xsimpl
      \\ rpt strip_tac \\ qexists ‘x’ \\ xsimpl)
  \\ gvs [OPTION_TYPE_def]
  \\ xmatch
  \\ xlet ‘POSTve
             (λv. SEP_EXISTS refs1 s1.
                    STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k) *
                    HOL_STORE refs1 *
                    &(readLines1 st (MAP tokenize (tokens is_newline h)) refs = (M_success s1, refs1) ∧
                      READER_STATE_TYPE s1 v))
             (λe. SEP_EXISTS refs1 x.
                    STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k) *
                    HOL_STORE refs1 *
                    &(readLines1 st (MAP tokenize (tokens is_newline h)) refs = (M_failure x, refs1) ∧
                      HOL_EXN_TYPE x e))’
  >- (xapp_spec readLines1_spec
      \\ qexistsl [‘STDIO (forwardFD fs fd k) * INSTREAM_LINES #"\n" fd isv lines (forwardFD fs fd k)’,
                   ‘MAP tokenize (tokens is_newline h)’, ‘st’, ‘refs’]
      \\ xsimpl)
  >- (xsimpl \\ rpt strip_tac \\ qexistsl [‘k’, ‘lines’, ‘x’, ‘x'’]
      \\ gvs [toks_def, readLines1_APPEND, st_ex_bind_def] \\ xsimpl)
  \\ last_x_assum drule
  \\ disch_then (qspecl_then [‘forwardFD fs fd k’, ‘refs1’] assume_tac)
  \\ xapp
  \\ qexists ‘emp’ \\ xsimpl \\ rpt strip_tac
  \\ gvs [forwardFD_o, toks_def, readLines1_APPEND, st_ex_bind_def]
  >- (qexists ‘k + x’ \\ xsimpl)
  \\ qexistsl [‘k + x’, ‘x'’] \\ xsimpl
QED

Theorem read_file_spec:
  FILENAME fn fnv ∧ hasFreeFD fs ⇒
  app (p: 'ffi ffi_proj) read_file_v [fnv]
    (STDIO fs * HOL_STORE refs)
    (POSTv u.
      &UNIT_TYPE () u *
      STDIO (if inFS_fname fs fn then FST (read_from fs refs (SOME fn))
             else add_stderr fs (msg_bad_name fn)) *
      (if inFS_fname fs fn then HOL_STORE (FST (SND (read_from fs refs (SOME fn)))) else HOL_STORE refs))
Proof
  rpt strip_tac
  \\ xcf "read_file" (get_ml_prog_state ())
  \\ assume_tac init_state_v_thm
  \\ reverse (Cases_on ‘consistentFS fs’)
  >- (fs [STDIO_def, IOFS_def, wfFS_def] \\ xpull \\ fs [consistentFS_def] \\ res_tac \\ fs [])
  \\ reverse (Cases_on ‘STD_streams fs’) >- (fs [STDIO_def] \\ xpull)
  \\ reverse (Cases_on ‘inFS_fname fs fn’) \\ simp []
  >-
   (xhandle ‘POSTe ev. &BadFileName_exn ev * &(¬inFS_fname fs fn) * STDIO fs * HOL_STORE refs’
    >- (xlet_auto_spec (SOME openIn_STDIO_spec) \\ xsimpl)
    \\ fs [BadFileName_exn_def] \\ xcases \\ xlet_auto >- xsimpl
    \\ xapp_spec output_stderr_spec \\ qexistsl [‘HOL_STORE refs’, ‘msg_bad_name fn’, ‘fs’] \\ xsimpl)
  \\ qmatch_goalsub_abbrev_tac ‘$POSTv Q’ \\ xhandle ‘$POSTv Q’ \\ xsimpl \\ qunabbrev_tac ‘Q’
  \\ xlet_auto_spec (SOME (openIn_spec_lines |> Q.GEN ‘c0’ |> Q.SPEC ‘#"\n"’)) \\ xsimpl
  \\ qmatch_goalsub_abbrev_tac ‘STDIO fs1’
  \\ qmatch_goalsub_abbrev_tac ‘INSTREAM_LINES _ fd1 isv lines fs1’
  \\ ‘fd1 ≥ 3 ∧ fd1 ≤ fs.maxFD’ by
       (unabbrev_all_tac \\ imp_res_tac STD_streams_nextFD \\ simp []
        \\ irule nextFD_leX \\ fs [MIN_DEF] \\ every_case_tac \\ fs [])
  \\ ‘validFileFD fd1 fs1.infds’ by
       (unabbrev_all_tac \\ irule validFileFD_nextFD \\ simp []
        \\ irule nextFD_leX \\ fs [MIN_DEF] \\ every_case_tac \\ fs [])
  \\ ‘fs1 with infds updated_by ADELKEY fd1 = fs’ by
       (unabbrev_all_tac \\ irule openFileFS_ADELKEY_nextFD
        \\ irule nextFD_leX \\ fs [MIN_DEF] \\ every_case_tac \\ fs [])
  \\ ‘∀k. (forwardFD fs1 fd1 k).maxFD = fs.maxFD’ by
       (simp [forwardFD_def] \\ unabbrev_all_tac \\ simp [openFileFS_def]
        \\ every_case_tac \\ simp [openFile_def] \\ every_case_tac \\ gvs [])
  \\ simp [read_from_def, all_lines_from_def, readLines_readLines1, st_ex_bind_def, st_ex_return_def,
           GSYM all_lines_file_gen_all_lines_file]
  \\ ‘FLAT (MAP (MAP tokenize ∘ tokens is_newline) lines) = toks lines’ by simp [toks_def]
  \\ pop_assum SUBST1_TAC
  \\ Cases_on ‘readLines1 init_state (toks lines) refs’
  \\ rename1 ‘_ = (res, refs1)’
  \\ Cases_on ‘res’ \\ simp []
  >-
   (qmatch_goalsub_abbrev_tac ‘$POSTv Q’ \\ xhandle ‘$POSTv Q’ \\ xsimpl \\ qunabbrev_tac ‘Q’
    \\ xlet ‘POSTv v. SEP_EXISTS k.
               STDIO (forwardFD fs1 fd1 k) * INSTREAM_LINES #"\n" fd1 isv [] (forwardFD fs1 fd1 k) *
               HOL_STORE refs1 * &READER_STATE_TYPE a v’
    >-
     (xhandle ‘POSTv v. SEP_EXISTS k.
               STDIO (forwardFD fs1 fd1 k) * INSTREAM_LINES #"\n" fd1 isv [] (forwardFD fs1 fd1 k) *
               HOL_STORE refs1 * &READER_STATE_TYPE a v’
      >- (xapp_spec read_loop_spec
          \\ qexistsl [‘emp’, ‘init_state’, ‘refs’, ‘lines’, ‘fs1’, ‘fd1’] \\ xsimpl
          \\ rpt strip_tac \\ gvs [] \\ TRY (qexists ‘x’ \\ xsimpl))
      \\ xsimpl)
    \\ ‘validFileFD fd1 (forwardFD fs1 fd1 k).infds’ by simp [validFileFD_forwardFD]
    \\ ‘forwardFD fs1 fd1 k with infds updated_by ADELKEY fd1 = fs’ by simp [forwardFD_ADELKEY_same]
    \\ xlet ‘POSTv u. STDIO fs * HOL_STORE refs1’
    >- (xapp_spec closeIn_spec_lines
        \\ qexistsl [‘HOL_STORE refs1’, ‘[]’, ‘forwardFD fs1 fd1 k’, ‘fd1’, ‘#"\n"’] \\ simp [] \\ xsimpl)
    \\ xlet_auto >- (xcon \\ xsimpl)
    \\ drule_then (qspecl_then [‘p’, ‘refs1’] strip_assume_tac) context_spec
    \\ xlet_auto >- xsimpl
    \\ xlet_auto >- xsimpl
    \\ gvs [] \\ xapp
    \\ qexistsl [‘HOL_STORE refs'’, ‘msg_success a refs'.the_context’, ‘fs1 with infds updated_by ADELKEY fd1’]
    \\ xsimpl)
  \\ Cases_on ‘b’ \\ fs []
  \\ rename1 ‘INSTREAM_LINES _ fd1 isv _ fs1’
  \\ xhandle ‘POSTe ev. &HOL_EXN_TYPE (Failure m) ev * HOL_STORE refs1 * STDIO fs’
  >-
   (xlet ‘POSTe ev. &HOL_EXN_TYPE (Failure m) ev * HOL_STORE refs1 * STDIO fs’
    >-
     (xhandle ‘POSTe ev. SEP_EXISTS k lines'.
                  STDIO (forwardFD fs1 fd1 k) * INSTREAM_LINES #"\n" fd1 isv lines' (forwardFD fs1 fd1 k) *
                  HOL_STORE refs1 * &HOL_EXN_TYPE (Failure m) ev’
      >-
       (xapp_spec read_loop_spec
        \\ qexistsl [‘emp’, ‘init_state’, ‘refs’, ‘lines’, ‘fs1’, ‘fd1’] \\ xsimpl
        \\ rpt strip_tac \\ gvs [] \\ qexistsl [‘x’, ‘x'’] \\ xsimpl)
      \\ xcases
      \\ ‘validFileFD fd1 (forwardFD fs1 fd1 k).infds’ by simp [validFileFD_forwardFD]
      \\ ‘forwardFD fs1 fd1 k with infds updated_by ADELKEY fd1 = fs’ by simp [forwardFD_ADELKEY_same]
      \\ xlet ‘POSTv u. STDIO fs * HOL_STORE refs1’
      >- (xapp_spec closeIn_spec_lines
          \\ qexistsl [‘HOL_STORE refs1’, ‘lines'’, ‘forwardFD fs1 fd1 k’, ‘fd1’, ‘#"\n"’] \\ simp [] \\ xsimpl)
      \\ xraise \\ xsimpl)
    \\ xsimpl)
  \\ fs [HOL_EXN_TYPE_def] \\ xcases
  \\ xapp_spec output_stderr_spec \\ qexistsl [‘HOL_STORE refs1’, ‘m’, ‘fs’] \\ xsimpl
QED

Theorem inputAllTokensFrom_NONE_specialized:
  OPTION_TYPE FILENAME NONE fnv ∧ stdin_content fs = SOME text
  ⇒
  app (p: 'ffi ffi_proj) TextIO_inputAllTokensFrom_v
    [Litv (Char #"\n") ; fnv; is_newline_v; tokenize_v]
    (STDIO fs)
    (POSTv sv.
       STDIO (fastForwardFD fs 0) *
       &OPTION_TYPE (LIST_TYPE (LIST_TYPE READER_COMMAND_TYPE))
          (SOME (MAP (MAP tokenize ∘ tokens is_newline)
                     (lines_of (implode text)))) sv)
Proof
  strip_tac
  \\ rewrite_tac [GSYM lines_of_gen_lines_of]
  \\ irule inputAllTokensFrom_NONE
  \\ simp [theorem "is_newline_v_thm", tokenize_v_thm, is_newline_def]
QED

(* TODO Move? *)
Theorem all_lines_stdin_lines_of:
  stdin_content fs = SOME text ⇒ all_lines_stdin fs = lines_of (implode text)
Proof
  simp [stdin_content_def, all_lines_stdin_def, lines_of_def]
QED

Theorem read_from_NONE:
  OPTION_TYPE FILENAME NONE fnv ∧ stdin_content fs = SOME text
  ⇒
  app (p: 'ffi ffi_proj) read_from_v [fnv]
    (STDIO fs * HOL_STORE refs)
    (POSTv u.
      &UNIT_TYPE () u *
      STDIO (FST (read_from fs refs NONE)) *
      HOL_STORE (FST (SND (read_from fs refs NONE))))
Proof
  rpt strip_tac
  \\ xcf_with_def (fetch "-" "read_from_v_def")
  \\ assume_tac init_state_v_thm
  (* For using add_stdout_fastForwardFD *)
  \\ reverse (Cases_on ‘STD_streams fs’) >- (fs [STDIO_def] \\ xpull)
  \\ xlet ‘POSTv sv.
             &OPTION_TYPE (LIST_TYPE (LIST_TYPE READER_COMMAND_TYPE))
              (SOME (MAP (MAP tokenize ∘ tokens is_newline)
                         (lines_of (implode text)))) sv *
             STDIO (fastForwardFD fs 0) * HOL_STORE refs’
  >-
   (xapp_spec inputAllTokensFrom_NONE_specialized
    \\ first_assum $ irule_at (Pos hd) \\ simp []
    \\ qexists ‘HOL_STORE refs’ \\ xsimpl)
  \\ fs [OPTION_TYPE_def]
  \\ xmatch
  \\ IF_CASES_TAC >- (pop_assum mp_tac \\ EVAL_TAC)
  \\ reverse conj_tac >- (EVAL_TAC \\ fs [])
  \\ simp [read_from_def]
  \\ CASE_TAC \\ fs [all_lines_from_def]
  \\ drule_all_then assume_tac all_lines_stdin_lines_of \\ fs []
  \\ CASE_TAC \\ CASE_TAC \\ fs []
 >-
   (qmatch_goalsub_abbrev_tac ‘$POSTv Q’
    \\ xhandle ‘$POSTv Q’ \\ xsimpl
    \\ qunabbrev_tac ‘Q’
    \\ xlet_auto >- xsimpl
    \\ xlet_auto \\ xsimpl
    \\ xlet_auto >- xsimpl
    \\ xlet_auto >- (xcon \\ xsimpl)
    \\ rveq \\ fs []
    \\ rename1 ‘(M_success _, refs1)’
    \\ drule_then (qspecl_then [‘p’, ‘refs1’] strip_assume_tac) context_spec
    \\ xlet_auto >- xsimpl
    \\ xlet_auto >- xsimpl
    \\ rveq \\ fs []
    \\ xapp
    \\ instantiate
    \\ qexistsl [‘HOL_STORE refs'’, ‘fastForwardFD fs 0’]
    \\ simp [add_stdout_fastForwardFD]
    \\ xsimpl)
  \\ xhandle ‘POSTe ev.
                &HOL_EXN_TYPE (Failure m) ev *
                HOL_STORE r *
                STDIO (fastForwardFD fs 0)’
  >- (xlet_auto \\ xsimpl \\ xlet_auto \\ xsimpl)
  \\ fs [HOL_EXN_TYPE_def]
  \\ xcases
  \\ xapp_spec output_stderr_spec
  \\ instantiate
  \\ qexistsl [‘HOL_STORE r’, ‘fastForwardFD fs 0’]
  \\ simp [add_stderr_fastForwardFD]
  \\ xsimpl
QED

Theorem init_reader_spec:
  ∀uv state.
    (∃s. init_reader () refs = (M_success (), s)) ∧
    UNIT_TYPE () uv ⇒
      app (p: 'ffi ffi_proj) init_reader_v [uv]
        (HOL_STORE refs)
        (POSTv rv.
          SEP_EXISTS refs'.
            HOL_STORE refs' *
            &(init_reader () refs = (M_success (),refs')) *
            &UNIT_TYPE () rv)
Proof
  rw []
  \\ drule_then (qspecl_then [‘p’, ‘refs’] assume_tac) init_reader_spec
  \\ rfs [POSTve_POSTv, SEP_CLAUSES]
QED

Theorem reader_main_spec:
  (∃s. init_reader () refs = (M_success (), s)) ∧
  input_exists fs cl ⇒
    app (p:'ffi ffi_proj) reader_main_v
      [Conv NONE []]
      (COMMANDLINE cl * STDIO fs * HOL_STORE refs)
      (POSTv u.
        &UNIT_TYPE () u *
        STDIO (FST (reader_main fs refs (TL cl))))
Proof
  strip_tac
  \\ xcf_with_def (fetch "-" "reader_main_v_def")
  \\ reverse (Cases_on ‘wfcl cl’)
  >- (simp [COMMANDLINE_def] \\ xpull)
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ xlet_auto >- xsimpl
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ xlet_auto_spec (SOME CommandLine_arguments_spec)
  >- xsimpl
  \\ fs [input_exists_def]
  \\ simp [reader_main_def]
  \\ rename [‘init_reader _ _ = (_, refs')’]
  \\ CASE_TAC \\ fs []
  >-
   (fs [LIST_TYPE_def]
    \\ xmatch
    \\ xlet_auto >- (xcon \\ xsimpl)
    \\ xapp \\ simp [PULL_EXISTS]
    \\ qexistsl [‘COMMANDLINE cl’, ‘refs'’, ‘fs’, ‘inp’]
    \\ fs [stdin_def, stdin_content_def, OPTION_TYPE_def]
    \\ xsimpl)
  \\ rename [‘TL _ = h::t’]
  \\ Cases_on `t` \\ fs [LIST_TYPE_def]
  >-
   (Cases_on ‘h’ \\ fs [STRING_TYPE_def] \\ rveq
    \\ Cases_on ‘cl’ \\ fs [] \\ rveq
    \\ xmatch
    \\ IF_CASES_TAC >- (pop_assum mp_tac \\ EVAL_TAC)
    \\ reverse conj_tac >- (EVAL_TAC \\ fs [])
    \\ xapp_spec read_file_spec
    \\ fs [FILENAME_def, wfcl_def, validArg_def]
    \\ qmatch_goalsub_abbrev_tac ‘COMMANDLINE cl’
    \\ qexistsl [‘COMMANDLINE cl’, ‘refs'’, ‘fs’]
    \\ fs [MIN_DEF] \\ every_case_tac \\ fs [] \\ xsimpl)
  \\ rveq \\ fs []
  \\ rename1 ‘TL cl = x1::x2::x3’
  \\ Cases_on `x1` \\ Cases_on `x2` \\ fs [STRING_TYPE_def]
  \\ xmatch
  \\ IF_CASES_TAC >- (pop_assum mp_tac \\ EVAL_TAC)
  \\ reverse conj_tac >- (EVAL_TAC \\ fs [])
  \\ reverse conj_tac >- (EVAL_TAC \\ fs [])
  \\ xapp_spec output_stderr_spec
  \\ Q.LIST_EXISTS_TAC [‘COMMANDLINE cl * HOL_STORE refs'’, ‘msg_usage’, ‘fs’]
  \\ xsimpl
  \\ simp [msg_usage_v_thm]
QED

(* ------------------------------------------------------------------------- *)
(* whole_prog_spec                                                           *)
(* ------------------------------------------------------------------------- *)

Theorem reader_whole_prog_spec:
  input_exists fs cl ⇒
    whole_prog_spec reader_main_v cl fs (SOME (HOL_STORE init_refs))
      ((=) (FST (reader_main fs init_refs (TL cl))))
Proof
  rw [whole_prog_spec_def]
  \\ qmatch_goalsub_abbrev_tac ‘fs1 = _ with numchars := _’
  \\ qexists_tac ‘fs1’ \\ qunabbrev_tac ‘fs1’
  \\ reverse conj_tac
  >-
   (fs [reader_main_def, read_from_def]
    \\ rpt (PURE_CASE_TAC \\ fs [])
    \\ fs [GSYM add_stdo_with_numchars, with_same_numchars,
           GSYM fastForwardFD_with_numchars])
  \\ irule reader_main_spec
  \\ Cases_on `init_reader () init_refs`
  \\ drule init_reader_success \\ rw []
QED

val th = prove_sem_thm "reader_main" "reader_prog" reader_whole_prog_spec;
val goal = find_term is_exists (concl th |> rator);

Theorem lemma[local]:
  ^goal
Proof
  irule_at Any HOL_STORE_init_precond \\ EVAL_TAC
  \\ once_rewrite_tac (find "refs_def" |> map (fn (_,(th,_,_)) => th))
  \\ simp []
  \\ rpt $ simp [Once cfStoreTheory.store2heap_aux_def]
QED

Theorem reader_semantics = th |> REWRITE_RULE [lemma];
