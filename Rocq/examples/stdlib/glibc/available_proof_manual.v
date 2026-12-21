From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import available_goal two_way_dynamic_lib.
Import naive_C_Rules.
Local Open Scope sac.

(* Provided by the generated auto proof.
Lemma proof_of_available_safety_wit_1 : available_safety_wit_1.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.
*)
(* Provided by the generated auto proof.
Lemma proof_of_available_safety_wit_2 : available_safety_wit_2.
Proof. LLM_pre_process ltac:(lia || int_auto). Qed.
*)
(* Provided by the generated auto proof.
Lemma proof_of_available_return_wit_1 : available_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (known + retval).
  split_pure_spatial; [cancel (UCharArray.full h total bytes); cancel | split_pures; dump_pre_spatial; lia].
Qed.
*)
(* Provided by the generated auto proof.
Lemma proof_of_available_return_wit_2 : available_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (known + retval).
  split_pure_spatial; [cancel (UCharArray.full h total bytes); cancel | split_pures; dump_pre_spatial; lia].
Qed.
*)
(* Provided by the generated auto proof.
Lemma proof_of_available_return_wit_3 : available_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists known.
  split_pure_spatial; [cancel (UCharArray.full h total bytes); cancel | split_pures; dump_pre_spatial; lia].
Qed.
*)
(* Provided by the generated auto proof.
Lemma proof_of_available_partial_solve_wit_1 : available_partial_solve_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.
*)
