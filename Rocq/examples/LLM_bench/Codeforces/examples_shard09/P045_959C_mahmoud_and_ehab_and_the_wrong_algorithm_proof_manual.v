From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P045_959C_mahmoud_and_ehab_and_the_wrong_algorithm_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof seed_lists_properties__invariant_construction as Hseed.
  destruct Hseed as [Huslen [Hvslen Hseed]].
  Exists (1 :: 1 :: 1 :: 2 :: 2 :: nil) (2 :: 3 :: 4 :: 5 :: 6 :: nil).
  split_pure_spatial.
  - repeat rewrite IntArray.seg_unfold.
    repeat rewrite IntArray.seg_empty.
    simpl.
    rewrite Z.add_0_r.
    cancel.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Huslen.
    + dump_pre_spatial. exact Hvslen.
    + dump_pre_spatial. exact Hseed.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec i m) as [Hlt|Hge].
  - rewrite !app_Znth1 by lia. apply PreH9; lia.
  - assert (i = m) by lia. subst i.
    rewrite !app_Znth2 by lia.
    rewrite PreH7, PreH8, Z.sub_diag, !Znth0_cons.
    repeat split; intros; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_3 : solver_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.



Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hm : m = n - 1) by lia.
  rewrite Hm in *.
  assert (Hlen : Zlength (combine us vs) = n - 1).
  { rewrite Zlength_combine_eq__final_semantics; lia. }
  assert (Hwrong : WrongTree n (combine us vs)).
  { apply indexed_double_star_wrong__final_semantics; try lia. intros i Hi. apply PreH9. lia. }
  pose proof (canonical_star_correct__final_semantics n ltac:(lia)) as Hcorrect.
  Exists (Some (combine us vs), Some (map (fun x => (1,x)) (SumLib.ZRange.Zrange 2 (n+1)))) (combine us vs) us vs.
  split_pure_spatial.
  - rewrite !IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full eu 0 (n - 1) us).
    sep_apply_l_atomic (IntArray.seg_to_full ev 0 (n - 1) vs).
    replace (eu + 0 * sizeof(INT)) with eu by lia.
    replace (ev + 0 * sizeof(INT)) with ev by lia.
    replace (n - 1 - 0) with (n - 1) by lia.
    repeat progress cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. simpl. split; right; eexists; split; [reflexivity | exact Hwrong | reflexivity | exact Hcorrect].
    + reflexivity.
    + reflexivity.
    + exact Hlen.
    + exact PreH7.
    + exact PreH8.
    + intros i Hi.
      rewrite (Znth_indep (combine us vs) i inhabitant (0,0)) by lia.
      rewrite combine_Znth_pair__final_semantics by lia.
      split; reflexivity.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (no_wrong_tree_below_six__final_semantics n ltac:(lia)) as Hwrong.
  pose proof (canonical_star_correct__final_semantics n PreH2) as Hcorrect.
  Exists ((@None (list (Z * Z))), Some (map (fun x => (1,x)) (SumLib.ZRange.Zrange 2 (n+1)))).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. simpl. split.
      * left. split; [reflexivity | exact Hwrong].
      * right. eexists. split; [reflexivity | exact Hcorrect].
    + reflexivity.
    + reflexivity.
Qed.

