From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_goal.
From SimpleC.EE.LLM_bench.Algorithms.kosaraju Require Import dfs2_proof_auto.
Import naive_C_Rules.
From MonadLib Require Export MonadLib.
From MonadLib.MonadErr Require Export StateRelMonadErr.
From MonadLib.MonadErr Require Import MonadErrHoare.
Export MonadNotation.
Local Open Scope monad.
From AUXLib Require Import relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.Kosaraju.
Require Import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_lib.
Local Open Scope sac.

Ltac dfs2_destruct_known_csr_wf2 :=
  repeat match goal with
  | H : csr_wf2 _ _ _ _ _ |- _ =>
      unfold csr_wf2 in H;
      destruct H as
        [? [? [? [? [? [? [? [? [? ?]]]]]]]]]
  end.

Ltac dfs2_rewrite_same_replace :=
  repeat match goal with
  | |- context [Znth ?i (replace_Znth ?i ?v ?l) ?d] =>
      rewrite (Znth_replace_eq l i v d) by lia
  | H : context [Znth ?i (replace_Znth ?i ?v ?l) ?d] |- _ =>
      rewrite (Znth_replace_eq l i v d) in H by lia
  | |- context [Zlength (replace_Znth ?i ?v ?l)] =>
      rewrite Zlength_replace_Znth
  | H : context [Zlength (replace_Znth ?i ?v ?l)] |- _ =>
      rewrite Zlength_replace_Znth in H
  end.

Ltac dfs2_solve_replace_neq_once :=
  match goal with
  | |- context [Znth ?w (replace_Znth ?r ?v ?l) ?d] =>
      destruct (Z.eq_dec w r) as [-> | ?];
      [ rewrite (Znth_replace_eq l r v d) by lia
      | rewrite (Znth_replace_neq l w r v d) by lia ]
  | H : context [Znth ?w (replace_Znth ?r ?v ?l) ?d] |- _ =>
      destruct (Z.eq_dec w r) as [-> | ?];
      [ rewrite (Znth_replace_eq l r v d) in H by lia
      | rewrite (Znth_replace_neq l w r v d) in H by lia ]
  end.

Ltac dfs2_solve_split :=
  subst;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | |- forall _, _ => intro
  | |- _ -> _ => intro
  end;
  try solve
    [ eapply csr_wf2_vis_sid_replace_Znth; eauto; lia
    | match goal with
      | |- safeExec _ (dfs_scc_from ?g ?fc ?fr ?root ?u (Znth ?u ?fr 0)) _ =>
          change (Znth u fr 0) with (csr_lo u fr);
          eapply dfs2_entry_close; eauto; lia
      end ];
  dfs2_destruct_known_csr_wf2;
  try dfs2_rewrite_same_replace;
  try solve [eapply dfs2_entry_close; eauto; lia];
  try solve [assumption | reflexivity | lia | eauto];
  repeat (try dfs2_solve_replace_neq_once; try dfs2_rewrite_same_replace;
          try solve [eapply dfs2_entry_close; eauto; lia |
                     assumption | reflexivity | congruence | lia | eauto]).
Lemma proof_of_dfs2_entail_wit_1_1_split_goal_1 : dfs2_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_2 : dfs2_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_3 : dfs2_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_4 : dfs2_entail_wit_1_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_5 : dfs2_entail_wit_1_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_6 : dfs2_entail_wit_1_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_7 : dfs2_entail_wit_1_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_8 : dfs2_entail_wit_1_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_9 : dfs2_entail_wit_1_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_10 : dfs2_entail_wit_1_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_11 : dfs2_entail_wit_1_1_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_12 : dfs2_entail_wit_1_1_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1_split_goal_13 : dfs2_entail_wit_1_1_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_1 : dfs2_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_7.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_8.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_9.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_10.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_11.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_12.
  - Goal_apply proof_of_dfs2_entail_wit_1_1_split_goal_13.
Qed. 

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_1 : dfs2_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_2 : dfs2_entail_wit_1_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_3 : dfs2_entail_wit_1_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_4 : dfs2_entail_wit_1_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_5 : dfs2_entail_wit_1_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_6 : dfs2_entail_wit_1_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_7 : dfs2_entail_wit_1_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_8 : dfs2_entail_wit_1_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_9 : dfs2_entail_wit_1_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_10 : dfs2_entail_wit_1_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_11 : dfs2_entail_wit_1_2_split_goal_11.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_12 : dfs2_entail_wit_1_2_split_goal_12.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2_split_goal_13 : dfs2_entail_wit_1_2_split_goal_13.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_1_2 : dfs2_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_7.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_8.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_9.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_10.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_11.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_12.
  - Goal_apply proof_of_dfs2_entail_wit_1_2_split_goal_13.
Qed. 

Lemma proof_of_dfs2_entail_wit_2_split_goal_1 : dfs2_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.

Lemma proof_of_dfs2_entail_wit_2_split_goal_2 : dfs2_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dfs2_solve_split.
Qed.











Lemma proof_of_dfs2_entail_wit_2 : dfs2_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_2_split_goal_2.
Qed. 

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_1 : dfs2_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec (Znth w vis2_m 0) 0) as [Hmid_zero | Hmid_marked].
  - pose proof (PreH7 w H H0 Hmid_zero) as Hsid_out_midroot.
    assert (Hsid_midroot_oldroot :
      Znth root0 sid_m 0 =
      Znth root0 sid_l 0).
    { destruct (Z.eq_dec
        (Znth root0 vis2_l 0) 0)
        as [Hroot_old_zero | Hroot_old_marked].
      - apply PreH29; try assumption; lia.
      - apply PreH28; try assumption; lia. }
    congruence.
  - pose proof (PreH6 w H Hmid_marked) as Hsid_out_mid.
    pose proof (PreH29 w H Hmid_marked H1) as Hsid_mid_oldroot.
    congruence.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_2 : dfs2_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 w H H0) as Hmid_marked.
  pose proof (PreH6 w H Hmid_marked) as Hout_mid.
  pose proof (PreH28 w H H0) as Hmid_old.
  congruence.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_3 : dfs2_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_4 : dfs2_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_5 : dfs2_entail_wit_3_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec j i) as [Hlt | Hge].
  - apply PreH5.
    + unfold csr_wf2 in PreH9.
      destruct PreH9 as
        [_ [_ [_ [_ [_ [_ [_ [Hcol [_ _]]]]]]]]].
      rewrite <- PreH11.
      apply Hcol.
      lia.
    + apply PreH25; lia.
  - assert (j = i) by lia.
    subst j.
    rewrite <- PreH32.
    exact PreH4.
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_6 : dfs2_entail_wit_3_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1_split_goal_7 : dfs2_entail_wit_3_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_dfs2_entail_wit_3_1 : dfs2_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_4.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_5.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_6.
  - Goal_apply proof_of_dfs2_entail_wit_3_1_split_goal_7.
Qed. 

Lemma proof_of_dfs2_entail_wit_3_2_split_goal_1 : dfs2_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply dfs2_skip_close; eauto.
  - rewrite <- PreH7; exact PreH10.
  - rewrite <- PreH26, PreH4; lia.
  - rewrite <- PreH26; exact PreH1.
Qed.









Lemma proof_of_dfs2_entail_wit_3_2 : dfs2_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_entail_wit_3_2_split_goal_1.
Qed. 

Lemma proof_of_dfs2_return_wit_1_split_goal_1 : dfs2_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply dfs2_return_close; eauto.
  rewrite <- PreH7; lia.
Qed.







Lemma proof_of_dfs2_return_wit_1 : dfs2_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_return_wit_1_split_goal_1.
Qed. 

Lemma proof_of_dfs2_partial_solve_wit_13_pure_split_goal_1 : dfs2_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst v.
  assert (Hrecurse :
    safeExec
      (pre_dfs2 g fadj_col_l
         fadj_row_l vis2_m sid_m root_v)
      (bind (dfs_scc g root0
        (Znth i fadj_col_l 0))
        (dfs_scc_fromK g fadj_col_l
          fadj_row_l root0
          u0 (i + 1))) X).
  { eapply (dfs2_recurse_close g fadj_col_l
      fadj_row_l root0 u0 i
      vis2_m sid_m root_v X).
    - rewrite <- PreH21. exact PreH24.
    - rewrite PreH18. lia.
    - exact PreH15.
    - exact PreH19. }
  split_pures.
  all: dump_pre_spatial; try assumption.
Qed.

Lemma proof_of_dfs2_partial_solve_wit_13_pure : dfs2_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_dfs2_partial_solve_wit_13_pure_split_goal_1.
Qed. 
