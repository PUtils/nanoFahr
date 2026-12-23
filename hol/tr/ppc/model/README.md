# The PowerPC model backend P is proved against

A copy of the semantic theories of HOL4's PowerPC model, `examples/machine-code/instruction-set-models/ppc` (HOL commit 9783a49):
`ppc_coretypes`, `ppc_ast`, `ppc_seq_monad`, `ppc_opsem`, `ppc_decoder` and `ppc_`. Its libraries and tests are left out; the shared
`common` theories (`bit_list`, `decoder`, `opmon`) are used from HOL as they are.

The copy differs from HOL's in three lines of `ppc_opsemScript.sml`, all of them corrections, and a comment above them. The error is
reported upstream as https://github.com/HOL-Theorem-Prover/HOL/issues/2258.

| Instruction | HOL's model | Here, as the PowerPC architecture has it |
|---|---|---|
| `srw` | `x >> n` (arithmetic) | `x >>> n` (logical) |
| `sraw` | `x >>> n` (logical) | `x >> n` (arithmetic) |
| `srawi` | `x >>> n` (logical) | `x >> n` (arithmetic) |

In HOL4, `>>` is `word_asr` and `>>>` is `word_lsr`; the model's x86 sibling uses them that way round. Nothing else is added: every
instruction the backend uses is one the model already specifies. To check the copy:

    diff -r $HOLDIR/examples/machine-code/instruction-set-models/ppc hol/tr/ppc/model
