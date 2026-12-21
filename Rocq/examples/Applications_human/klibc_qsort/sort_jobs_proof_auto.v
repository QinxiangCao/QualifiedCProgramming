From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_c_program.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
From SimpleC.EE.Applications_human.klibc_qsort Require Import sort_jobs_c_program_spec.
Import sort_jobs_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Require Import SimpleC.EE.Applications_human.klibc_qsort.sort_jobs_lib.
Local Open Scope sac_scope.

Lemma proof_of_cmp_job_priority_safety_wit_1 : cmp_job_priority_safety_wit_1.
Proof. Admitted.

Lemma proof_of_cmp_job_priority_safety_wit_2 : cmp_job_priority_safety_wit_2.
Proof. Admitted.

Lemma proof_of_cmp_job_priority_safety_wit_3 : cmp_job_priority_safety_wit_3.
Proof. Admitted.

Lemma proof_of_cmp_job_priority_safety_wit_4 : cmp_job_priority_safety_wit_4.
Proof. Admitted.

Lemma proof_of_cmp_job_priority_partial_solve_wit_1 : cmp_job_priority_partial_solve_wit_1.
Proof. Admitted.

Lemma proof_of_cmp_job_priority_partial_solve_wit_2 : cmp_job_priority_partial_solve_wit_2.
Proof. Admitted.

