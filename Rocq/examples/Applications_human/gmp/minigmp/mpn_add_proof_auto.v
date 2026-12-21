From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_c_program_spec.
Import mpn_add_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mpn_add_safety_wit_1_non_alias : mpn_add_safety_wit_1_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_safety_wit_2_rp_eq_ap : mpn_add_safety_wit_2_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_safety_wit_3_rp_eq_bp : mpn_add_safety_wit_3_rp_eq_bp.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_1_non_alias : mpn_add_entail_wit_1_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_2_rp_eq_ap : mpn_add_entail_wit_2_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_3_rp_eq_bp : mpn_add_entail_wit_3_rp_eq_bp.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_5_rp_eq_ap : mpn_add_entail_wit_5_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_6_non_alias : mpn_add_entail_wit_6_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_7_non_alias : mpn_add_entail_wit_7_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_8_rp_eq_ap : mpn_add_entail_wit_8_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_entail_wit_9_rp_eq_bp : mpn_add_entail_wit_9_rp_eq_bp.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_1_rp_eq_ap : mpn_add_partial_solve_wit_1_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_2_rp_eq_bp : mpn_add_partial_solve_wit_2_rp_eq_bp.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_3_non_alias : mpn_add_partial_solve_wit_3_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_4_non_alias : mpn_add_partial_solve_wit_4_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_5_non_alias : mpn_add_partial_solve_wit_5_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_6_rp_eq_ap : mpn_add_partial_solve_wit_6_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_7_rp_eq_bp : mpn_add_partial_solve_wit_7_rp_eq_bp.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_8_non_alias : mpn_add_partial_solve_wit_8_non_alias.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_9_rp_eq_ap : mpn_add_partial_solve_wit_9_rp_eq_ap.
Proof. Admitted.

Lemma proof_of_mpn_add_partial_solve_wit_10_rp_eq_bp : mpn_add_partial_solve_wit_10_rp_eq_bp.
Proof. Admitted.

