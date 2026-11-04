(* Prints what each theorem depends on. `make check-axioms` fails unless every
   line reports no axioms. *)

From NanoFahr Require Import Machine Step Theorems Isolation Invariants Encoding File.

Print Assumptions memory_confinement.
Print Assumptions out_of_bounds_traps.
Print Assumptions pc_stays_in_code.
Print Assumptions capability_safety.
Print Assumptions fuel_decreases.
Print Assumptions fuel_is_the_sum_of_costs.
Print Assumptions termination.
Print Assumptions instance_frame.
Print Assumptions non_interference.
Print Assumptions host_unreachable_without_capability.
Print Assumptions run_host_independent.
Print Assumptions granted_call_is_exact.
Print Assumptions ungranted_call_traps.
Print Assumptions read_confinement.
Print Assumptions run_read_confinement.
Print Assumptions hostio_exact.
Print Assumptions hostio_denied.
Print Assumptions hostio_out_of_bounds.
Print Assumptions hostio_too_large.
Print Assumptions hostio_bad_host_writes_nothing.
Print Assumptions hostio_write_confined.
Print Assumptions read_bytes_exact.
Print Assumptions initial_state_wf.
Print Assumptions step_preserves_wf.
Print Assumptions run_preserves_wf.
Print Assumptions decode_encode.
Print Assumptions encode_decode.
Print Assumptions encoding_unique.
Print Assumptions imm_range.
Print Assumptions bytes_unique.
Print Assumptions parse_accepted.
Print Assumptions magic_required.
Print Assumptions parse_serialize.
Print Assumptions loaded_modules.
Print Assumptions serialize_parse.
Print Assumptions grant_within_allowed.
Print Assumptions grant_only_requested.
Print Assumptions grant_refused.
Print Assumptions loaded_state_wf.
Print Assumptions loaded_code_exact.
Print Assumptions loaded_mem_exact.
Print Assumptions loaded_sizes.
Print Assumptions requested_range.
Print Assumptions step_pc_fuel.
Print Assumptions module_off_traps.
Print Assumptions step_floats_unreachable.
Print Assumptions run_floats_unreachable.
