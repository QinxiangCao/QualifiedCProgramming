From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_invert_c_program.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_invert_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_invert_c_program_spec.
Import mpn_div_qr_1_invert_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac_scope.

Lemma proof_of_mpn_div_qr_1_invert_safety_wit_1 : mpn_div_qr_1_invert_safety_wit_1.
Proof. Admitted.

Lemma proof_of_mpn_div_qr_1_invert_safety_wit_2 : mpn_div_qr_1_invert_safety_wit_2.
Proof. Admitted.

Lemma proof_of_mpn_div_qr_1_invert_partial_solve_wit_1 : mpn_div_qr_1_invert_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_mpn_div_qr_1_invert_partial_solve_wit_2 : mpn_div_qr_1_invert_partial_solve_wit_2.
Proof. Admitted.

