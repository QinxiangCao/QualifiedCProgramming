From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.stdlib.glibc Require Import memmove_loops_h_program_spec.
Import Snaive_C_Rules64.
Require Import SimpleC.EE.stdlib.glibc.memmove_lib.
Require Import SimpleC.EE.stdlib.glibc.memmove_contract_lib.
Local Open Scope sac_scope.

Module SpecProof <: memmove_loops_h_program_spec.Specs.Spec_Correct.

Lemma proof_of_mm_copy_forward_default_entail_direction_spec :
  forall {CEnv : CNotation.CEnv},
    @memmove_loops_h_program_spec.Specs.mm_copy_forward.mm_copy_forward_default_entail_direction_spec CEnv.
Proof.
  intro CEnv.
  LLM_pre_process ltac:(lia || int_auto).
  intros until n. Intros.
  Exists b1 n1 b2 n2 m.
  match goal with
  | |- (_ |-- _ ** (?P -* ?P)) =>
      assert (Hframe : emp |-- P -* P) by (apply_sepcon_adjoint; elim_emp; cancel);
      sep_apply_r_atomic Hframe
  end.
  elim_emp.
  match goal with H : mm_forward_ok _ _ _ |- _ => destruct H as [Hdir|Hdir] end.
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; auto.
  - Right. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; auto; lia.
Qed.

End SpecProof.

