From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_int_c_program.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_int_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_int_c_program_spec.
Import qsort_int_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_int_lib.
Local Open Scope sac_scope.

Lemma proof_of_cmp_int_safety_wit_1 : cmp_int_safety_wit_1.
Proof. Admitted.

Lemma proof_of_cmp_int_safety_wit_2 : cmp_int_safety_wit_2.
Proof. Admitted.

Lemma proof_of_cmp_int_safety_wit_3 : cmp_int_safety_wit_3.
Proof. Admitted.

Lemma proof_of_cmp_int_safety_wit_4 : cmp_int_safety_wit_4.
Proof. Admitted.

Lemma proof_of_sort_ints_return_wit_1 : sort_ints_return_wit_1.
Proof. Admitted.

Lemma proof_of_sort_ints_partial_solve_wit_1 : sort_ints_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_median_of_three_safety_wit_1 : median_of_three_safety_wit_1.
Proof. Admitted.

Lemma proof_of_median_of_three_safety_wit_2 : median_of_three_safety_wit_2.
Proof. Admitted.

Lemma proof_of_median_of_three_return_wit_1 : median_of_three_return_wit_1.
Proof. Admitted.

Lemma proof_of_median_of_three_partial_solve_wit_1 : median_of_three_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_median_of_three_partial_solve_wit_2 : median_of_three_partial_solve_wit_2.
Proof. Admitted.

