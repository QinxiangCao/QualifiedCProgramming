Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_c_program.
#[local] Existing Instance P002_1382A_common_subsequence_c_program.ProgramCEnv | 0.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P002_1382A_common_subsequence_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P002_1382A_common_subsequence_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P002_1382A_common_subsequence_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.





Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (repeat_Z 0 1001).
  simpl.
  split_pure_spatial.
  - cancel (CharArray.full &( "seen") 1001 (repeat_Z 0 1001)).
    cancel (IntArray.full a n left).
    cancel (IntArray.full b m right).
  - split_pures.
    all: dump_pre_spatial.
    all: try firstorder; try lia.
    + left. unfold repeat_Z. apply Znth_repeat.
    + unfold repeat_Z in H0.
      rewrite Znth_repeat in H0.
      lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as Hi.
  destruct H as [Hv Hseen].
  destruct (Z.eq_dec v (Znth i left 0)) as [Heq|Hneq].
  - exists i. split; [lia|symmetry; exact Heq].
  - rewrite Znth_replace_Znth_Diff in Hseen by lia.
    destruct (PreH15 v (conj Hv Hseen)) as [k [Hk Heq]].
    exists k. split; [lia|exact Heq].
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as Hi.
  pose proof (PreH8 k ltac:(lia)) as Hk.
  destruct (Z.eq_dec (Znth k left 0) (Znth i left 0)) as [Heq|Hneq].
  - rewrite Heq, Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH14. split; [lia|].
    assert (k <> i) by (intro Heq; subst k; contradiction). lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as Hi.
  destruct (Z.eq_dec v (Znth i left 0)) as [Heq|Hneq].
  - subst v. rewrite Znth_replace_Znth_Same by lia. right; reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH13; lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_4 : solver_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth.
  exact PreH12.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  firstorder lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  firstorder lia.
Qed.











Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmember : forall (x : Z) (xs l : list Z),
      ListLib.General.IndexedElements.is_subsequence (x :: xs) l ->
      exists k, 0 <= k < Zlength l /\ Znth k l 0 = x).
  {
    intros x xs l. revert x xs.
    induction l as [| head_value l IH]; intros x xs Hsub.
    - simpl in Hsub. contradiction.
    - simpl in Hsub. destruct Hsub as [Htail | [Hx Htail]].
      + specialize (IH x xs Htail) as [k [[Hk0 Hklen] Hval]].
        exists (k + 1). split.
        * rewrite Zlength_cons. lia.
        * rewrite Znth_cons by lia.
          replace (k + 1 - 1) with k by lia. exact Hval.
      + subst x. exists 0. split.
        * rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia.
        * apply Znth0_cons.
  }
  Left.
  Exists None.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold Spec. left. split; [reflexivity |].
      intros [c [Hnonempty [Hleft Hright]]].
      destruct c as [| x xs]; [contradiction |].
      destruct (Hmember x xs left Hleft) as [kl [[Hkl0 Hkln] Hkl]].
      destruct (Hmember x xs right Hright) as [kr [[Hkr0 Hkrn] Hkr]].
      specialize (PreH14 kl ltac:(lia)).
      specialize (PreH16 kr ltac:(lia)).
      rewrite Hkl in PreH14.
      rewrite Hkr in PreH16.
      lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsingle : forall (x : Z) (l : list Z) (k : Z),
      0 <= k < Zlength l -> Znth k l 0 = x ->
      ListLib.General.IndexedElements.is_subsequence (x :: nil) l).
  {
    intros x l. induction l as [| head_value l IH]; intros k Hrange Hval.
    - rewrite Zlength_nil in Hrange. lia.
    - simpl. destruct (Z.eq_dec k 0) as [-> | Hk].
      + right. split.
        * rewrite Znth0_cons in Hval. symmetry. exact Hval.
        * destruct l; simpl; trivial.
      + left. apply (IH (k - 1)).
        * rewrite Zlength_cons in Hrange. split; lia.
        * rewrite Znth_cons in Hval by lia. exact Hval.
  }
  assert (Hxrange : 0 <= Znth j right 0 < 1001).
  { pose proof (PreH9 j ltac:(lia)) as Hj. lia. }
  specialize (PreH13 (Znth j right 0) Hxrange).
  assert (Hseen : Znth (Znth j right 0) seen_l 0 = 1) by lia.
  destruct (PreH15 (Znth j right 0) ltac:(tauto))
    as [kl [[Hkl0 Hkln] Hkl]].
  Right.
  Exists (Some (Znth j right 0 :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold Spec. right. exists (Znth j right 0 :: nil). split; [reflexivity |].
      unfold MaxMin.min_object_of_subset. split.
      * unfold CommonNonempty. split; [discriminate |]. split.
        -- apply (Hsingle (Znth j right 0) left kl); [lia | exact Hkl].
        -- apply (Hsingle (Znth j right 0) right j); [lia | reflexivity].
      * intros c Hcommon. unfold CommonNonempty in Hcommon.
        destruct Hcommon as [Hnonempty _].
        destruct c as [| y ys]; [contradiction |].
        rewrite !Zlength_cons, Zlength_nil.
        pose proof (Zlength_nonneg ys). lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma verified_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists seen_l.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros k Hk.
    destruct (Z.eq_dec k j) as [Heq | Hneq].
    + subst k. exact PreH17.
    + apply PreH16. lia.
Qed.
