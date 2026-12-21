From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mrz_realloc_if_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mrz_realloc_if_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mrz_realloc_if_c_program_spec.
Import mrz_realloc_if_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mrz_realloc_if_partial_solve_wit_1_raw : mrz_realloc_if_partial_solve_wit_1_raw.
Proof. Admitted.

Lemma proof_of_mrz_realloc_if_partial_solve_wit_2_preserving : mrz_realloc_if_partial_solve_wit_2_preserving.
Proof. Admitted.

