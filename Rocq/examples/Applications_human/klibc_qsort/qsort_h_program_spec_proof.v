From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_h_program_spec.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.klibc_qsort.qsort_lib.
Local Open Scope sac_scope.

Module SpecProof <: qsort_h_program_spec.Specs.Spec_Correct.

Lemma proof_of_qsort_default_entail_pure_bytes :
  forall {CEnv : CNotation.CEnv},
    @qsort_h_program_spec.Specs.qsort.qsort_default_entail_pure_bytes CEnv.
Proof.
  intro CEnv.
  LLM_pre_process ltac:(lia || int_auto).
  intros until compar. Intros.
  Exists A (qsort_pure_repr repr) le original rows.
  apply sepcon_cancel_end.
  - rewrite qsort_reprs_pure. LLM_pre_process ltac:(lia || int_auto); try cancel.
  - apply_sepcon_adjoint. elim_emp.
    Intros result sorted_rows. Exists result sorted_rows.
    rewrite qsort_reprs_pure. LLM_pre_process ltac:(lia || int_auto); try cancel.
Qed.

End SpecProof.

