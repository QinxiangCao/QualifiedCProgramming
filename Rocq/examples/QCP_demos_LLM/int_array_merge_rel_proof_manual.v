From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_merge_rel_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_merge_rel_proof_auto.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.int_array_merge_rel_lib.
Local Open Scope sac.

Lemma proof_of_merge_entail_wit_1_split_goal_1 : merge_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_merge_entail_wit_1 : merge_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_entail_wit_2_1 : merge_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (i - i) with 0 by lia.
  replace (j - j) with 0 by lia.
  replace (k - k) with 0 by lia.
  replace (i + 1 - i) with 1 by lia.
  replace (k + 1 - k) with 1 by lia.
  prop_apply (IntArray.seg_Zlength arr i (q + 1) l1). Intros.
  prop_apply (IntArray.seg_Zlength arr j (r + 1) l2). Intros.
  prop_apply (IntArray.seg_Zlength ret k (r + 1)
    (replace_Znth 0 (Znth 0 l1 0) l6)). Intros.
  sep_apply_l_atomic (IntArray.seg_split_to_seg arr i (i + 1) (q + 1) l1).
  - dump_pre_spatial. lia.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (IntArray.seg_merge_to_seg arr p i (i + 1) l4 (sublist 0 1 l1)).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (IntArray.seg_split_to_seg ret k (k + 1) (r + 1) (replace_Znth 0 (Znth 0 l1 0) l6)).
      * dump_pre_spatial. lia.
      * replace (k + 1 - k) with 1 by lia.
        sep_apply_l_atomic (IntArray.seg_merge_to_seg ret p k (k + 1) l3 (sublist 0 1 (replace_Znth 0 (Znth 0 l1 0) l6))).
        -- dump_pre_spatial. lia.
        -- Exists (sublist 1 (q + 1 - i) l1).
          Exists l2.
          Exists (l3 ++ sublist 0 1 (replace_Znth 0 (Znth 0 l1 0) l6)).
          Exists (l4 ++ sublist 0 1 l1).
          Exists l5.
          Exists (sublist 1 (r + 1 - k) (replace_Znth 0 (Znth 0 l1 0) l6)).
          apply split_pure_and_spatial_goals.
          { cancel. cancel. cancel. }
          { repeat apply split_pure_and_spatial_goals;
            try solve [dump_pre_spatial; lia].
            abstract (dump_pre_spatial;
              match goal with
              | Hlen1: Zlength l1 = _,
                Hlen2: Zlength l2 = _,
                Hlen6: Zlength (replace_Znth 0 (Znth 0 l1 0) l6) = _ |- _ =>
                  destruct l1 as [| x l1']; [rewrite Zlength_nil in Hlen1; lia |];
                  destruct l2 as [| y l2']; [rewrite Zlength_nil in Hlen2; lia |];
                  rewrite Zlength_replace_Znth in Hlen6;
                  destruct l6 as [| z l6']; [rewrite Zlength_nil in Hlen6; lia |];
              replace (i - i) with 0 in PreH1 by lia;
              replace (j - j) with 0 in PreH1 by lia;
              rewrite !Znth0_cons in PreH1;
              simpl in PreH1;
              cbn [replace_Znth sublist skipn firstn] in *;
              replace (sublist 1 (q + 1 - i) (x :: l1')) with l1' by
                (unfold sublist; simpl;
                 rewrite firstn_all2;
                 [reflexivity
                 | rewrite <- Hlen1; rewrite Zlength_correct; rewrite Nat2Z.id; lia]);
              replace (sublist 0 1 (replace_Znth 0 (Znth 0 (x :: l1') 0) (z :: l6')))
                with (x :: nil) by reflexivity;
              unfold merge_from_mid_rel in PreH4 at 1;
              prog_nf in PreH4;
              unfold_loop in PreH4;
              prog_nf in PreH4;
              unfold merge_body in PreH4 at 1;
              prog_nf in PreH4;
              safe_choice_l PreH4; try lia;
              unfold merge_from_mid_rel;
              exact PreH4
              end). }
Qed.

Lemma proof_of_merge_entail_wit_2_2 : merge_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (i - i) with 0 by lia.
  replace (j - j) with 0 by lia.
  replace (k - k) with 0 by lia.
  replace (j + 1 - j) with 1 by lia.
  replace (k + 1 - k) with 1 by lia.
  prop_apply (IntArray.seg_Zlength arr i (q + 1) l1). Intros.
  prop_apply (IntArray.seg_Zlength arr j (r + 1) l2). Intros.
  prop_apply (IntArray.seg_Zlength ret k (r + 1)
    (replace_Znth 0 (Znth 0 l2 0) l6)). Intros.
  sep_apply_l_atomic (IntArray.seg_split_to_seg arr j (j + 1) (r + 1) l2).
  - dump_pre_spatial. lia.
  - replace (j + 1 - j) with 1 by lia.
    sep_apply_l_atomic (IntArray.seg_merge_to_seg arr (q + 1) j (j + 1) l5 (sublist 0 1 l2)).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (IntArray.seg_split_to_seg ret k (k + 1) (r + 1) (replace_Znth 0 (Znth 0 l2 0) l6)).
      * dump_pre_spatial. lia.
      * replace (k + 1 - k) with 1 by lia.
        sep_apply_l_atomic (IntArray.seg_merge_to_seg ret p k (k + 1) l3 (sublist 0 1 (replace_Znth 0 (Znth 0 l2 0) l6))).
        -- dump_pre_spatial. lia.
        -- Exists l1.
          Exists (sublist 1 (r + 1 - j) l2).
          Exists (l3 ++ sublist 0 1 (replace_Znth 0 (Znth 0 l2 0) l6)).
          Exists l4.
          Exists (l5 ++ sublist 0 1 l2).
          Exists (sublist 1 (r + 1 - k) (replace_Znth 0 (Znth 0 l2 0) l6)).
          apply split_pure_and_spatial_goals.
          { cancel. cancel. cancel. }
          { repeat apply split_pure_and_spatial_goals;
            try solve [dump_pre_spatial; lia].
            abstract (dump_pre_spatial;
              match goal with
              | Hlen1: Zlength l1 = _,
                Hlen2: Zlength l2 = _,
                Hlen6: Zlength (replace_Znth 0 (Znth 0 l2 0) l6) = _ |- _ =>
                  destruct l1 as [| x l1']; [rewrite Zlength_nil in Hlen1; lia |];
                  destruct l2 as [| y l2']; [rewrite Zlength_nil in Hlen2; lia |];
                  rewrite Zlength_replace_Znth in Hlen6;
                  destruct l6 as [| z l6']; [rewrite Zlength_nil in Hlen6; lia |];
              replace (i - i) with 0 in PreH1 by lia;
              replace (j - j) with 0 in PreH1 by lia;
              rewrite !Znth0_cons in PreH1;
              simpl in PreH1;
              cbn [replace_Znth sublist skipn firstn] in *;
              replace (sublist 1 (r + 1 - j) (y :: l2')) with l2' by
                (unfold sublist; simpl;
                 rewrite firstn_all2;
                 [reflexivity
                 | rewrite <- Hlen2; rewrite Zlength_correct; rewrite Nat2Z.id; lia]);
              replace (sublist 0 1 (replace_Znth 0 (Znth 0 (y :: l2') 0) (z :: l6')))
                with (y :: nil) by reflexivity;
              unfold merge_from_mid_rel in PreH4 at 1;
              prog_nf in PreH4;
              unfold_loop in PreH4;
              prog_nf in PreH4;
              unfold merge_body in PreH4 at 1;
              prog_nf in PreH4;
              safe_choice_r PreH4; try lia;
              unfold merge_from_mid_rel;
              exact PreH4
              end). }
Qed.

Lemma proof_of_merge_entail_wit_3_1 : merge_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr i (q + 1) l1).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l1) as Hnonneg.
  Left.
  Exists l1 l2 l3 l4 l5 l6.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_merge_entail_wit_3_2_split_goal_1 : merge_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_merge_entail_wit_3_2 : merge_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr j (r + 1) l2).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l2) as Hnonneg.
  Exists l1 l2 l3 l4 l5 l6.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_merge_entail_wit_4 : merge_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (i - i) with 0 by lia.
  replace (k - k) with 0 by lia.
  replace (i + 1 - i) with 1 by lia.
  replace (k + 1 - k) with 1 by lia.
  prop_apply (IntArray.seg_Zlength arr i (q + 1) l1). Intros.
  prop_apply (IntArray.seg_Zlength arr j (r + 1) l2). Intros.
  prop_apply (IntArray.seg_Zlength ret k (r + 1)
    (replace_Znth 0 (Znth 0 l1 0) l6)). Intros.
  sep_apply_l_atomic (IntArray.seg_split_to_seg arr i (i + 1) (q + 1) l1).
  - dump_pre_spatial. lia.
  - replace (i + 1 - i) with 1 by lia.
    sep_apply_l_atomic (IntArray.seg_merge_to_seg arr p i (i + 1) l4 (sublist 0 1 l1)).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (IntArray.seg_split_to_seg ret k (k + 1) (r + 1) (replace_Znth 0 (Znth 0 l1 0) l6)).
      * dump_pre_spatial. lia.
      * replace (k + 1 - k) with 1 by lia.
        sep_apply_l_atomic (IntArray.seg_merge_to_seg ret p k (k + 1) l3 (sublist 0 1 (replace_Znth 0 (Znth 0 l1 0) l6))).
        -- dump_pre_spatial. lia.
        -- Right.
          Exists (sublist 1 (q + 1 - i) l1).
          Exists l2.
          Exists (l3 ++ sublist 0 1 (replace_Znth 0 (Znth 0 l1 0) l6)).
          Exists (l4 ++ sublist 0 1 l1).
          Exists l5.
          Exists (sublist 1 (r + 1 - k) (replace_Znth 0 (Znth 0 l1 0) l6)).
          apply split_pure_and_spatial_goals.
          { cancel. cancel. cancel. }
          { repeat apply split_pure_and_spatial_goals;
            try solve [dump_pre_spatial; lia].
            abstract (dump_pre_spatial;
              match goal with
              | Hlen1: Zlength l1 = _,
                Hlen2: Zlength l2 = _,
                Hlen6: Zlength (replace_Znth 0 (Znth 0 l1 0) l6) = _ |- _ =>
              destruct l1 as [| x l1']; [rewrite Zlength_nil in Hlen1; lia |];
              destruct l2 as [| y l2'];
                [| rewrite Zlength_cons in Hlen2; pose proof (Zlength_nonneg l2'); lia];
              rewrite Zlength_replace_Znth in Hlen6;
              destruct l6 as [| z l6']; [rewrite Zlength_nil in Hlen6; lia |];
              replace (sublist 1 (q + 1 - i) (x :: l1')) with l1' by
                (unfold sublist; simpl;
                 rewrite firstn_all2;
                 [reflexivity
                 | rewrite <- Hlen1; rewrite Zlength_correct; rewrite Nat2Z.id; lia]);
              replace (sublist 0 1 (replace_Znth 0 (Znth 0 (x :: l1') 0) (z :: l6')))
                with (x :: nil) by reflexivity;
              unfold merge_from_mid_rel in PreH2 at 1;
              prog_nf in PreH2;
              unfold_loop in PreH2;
              prog_nf in PreH2;
              unfold merge_body in PreH2 at 1;
              prog_nf in PreH2;
              unfold merge_from_mid_rel;
              prog_nf;
              unfold_loop;
              prog_nf;
              unfold merge_body at 1;
              destruct l1' as [| u l1''];
              prog_nf;
              try rewrite <- app_assoc;
              simpl;
              exact PreH2
              end). }
Qed.

Lemma proof_of_merge_entail_wit_5_1_split_goal_1 : merge_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr i (q + 1) l1).
  Intros_p Hlen.
  assert (Hl : l1 = nil) by (apply Zlength_nil_inv; lia).
  dump_pre_spatial. subst l1. exact PreH2.
Qed.

Lemma proof_of_merge_entail_wit_5_1_split_goal_spatial : merge_entail_wit_5_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH10.
  sep_apply_l_atomic (IntArray.seg_nil arr i l1).
  Intros_p Hl.
  cancel.
Qed.

Lemma proof_of_merge_entail_wit_5_1 : merge_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_entail_wit_5_1_split_goal_spatial.
  - Goal_apply proof_of_merge_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_merge_entail_wit_5_2_split_goal_1 : merge_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr i (q + 1) l1).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l1) as Hnonneg.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_merge_entail_wit_5_2_split_goal_2 : merge_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr i (q + 1) l1).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l1) as Hnonneg.
  assert (Hl : l1 = nil) by (apply Zlength_nil_inv; lia).
  dump_pre_spatial. subst l1. exact PreH2.
Qed.

Lemma proof_of_merge_entail_wit_5_2_split_goal_spatial : merge_entail_wit_5_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr i (q + 1) l1).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l1) as Hnonneg.
  assert (Hi : i = q + 1) by lia.
  rewrite <- Hi.
  sep_apply_l_atomic (IntArray.seg_nil arr i l1).
  Intros_p Hl.
  cancel.
Qed.

Lemma proof_of_merge_entail_wit_5_2 : merge_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_entail_wit_5_2_split_goal_spatial.
  - Goal_apply proof_of_merge_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_merge_entail_wit_5_2_split_goal_2.
Qed.

Lemma proof_of_merge_entail_wit_6 : merge_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (j - j) with 0 by lia.
  replace (k - k) with 0 by lia.
  replace (j + 1 - j) with 1 by lia.
  replace (k + 1 - k) with 1 by lia.
  prop_apply (IntArray.seg_Zlength arr j (r + 1) l2). Intros.
  prop_apply (IntArray.seg_Zlength ret k (r + 1)
    (replace_Znth 0 (Znth 0 l2 0) l6)). Intros.
  sep_apply_l_atomic (IntArray.seg_split_to_seg arr j (j + 1) (r + 1) l2).
  - dump_pre_spatial. lia.
  - replace (j + 1 - j) with 1 by lia.
    sep_apply_l_atomic (IntArray.seg_merge_to_seg arr (q + 1) j (j + 1) l5 (sublist 0 1 l2)).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (IntArray.seg_split_to_seg ret k (k + 1) (r + 1) (replace_Znth 0 (Znth 0 l2 0) l6)).
      * dump_pre_spatial. lia.
      * replace (k + 1 - k) with 1 by lia.
        sep_apply_l_atomic (IntArray.seg_merge_to_seg ret p k (k + 1) l3 (sublist 0 1 (replace_Znth 0 (Znth 0 l2 0) l6))).
        -- dump_pre_spatial. lia.
        -- Exists (sublist 1 (r + 1 - j) l2).
          Exists (l3 ++ sublist 0 1 (replace_Znth 0 (Znth 0 l2 0) l6)).
          Exists l4.
          Exists (l5 ++ sublist 0 1 l2).
          Exists (sublist 1 (r + 1 - k) (replace_Znth 0 (Znth 0 l2 0) l6)).
          repeat (split_pure_spatial || split_pures).
          --- cancel. cancel. cancel.
          --- dump_pre_spatial.
            abstract (
              match goal with
              | Hlen2: Zlength l2 = _,
                Hlen6: Zlength (replace_Znth 0 (Znth 0 l2 0) l6) = _ |- _ =>
              destruct l2 as [| y l2']; [rewrite Zlength_nil in Hlen2; lia |];
              rewrite Zlength_replace_Znth in Hlen6;
              destruct l6 as [| z l6']; [rewrite Zlength_nil in Hlen6; lia |];
              replace (sublist 1 (r + 1 - j) (y :: l2')) with l2' by
                (unfold sublist; simpl;
                 rewrite firstn_all2;
                 [reflexivity
                 | rewrite <- Hlen2; rewrite Zlength_correct; rewrite Nat2Z.id; lia]);
              replace (sublist 0 1 (replace_Znth 0 (Znth 0 (y :: l2') 0) (z :: l6')))
                with (y :: nil) by reflexivity;
              unfold merge_from_mid_rel in PreH2 at 1;
              prog_nf in PreH2;
              unfold_loop in PreH2;
              prog_nf in PreH2;
              unfold merge_body in PreH2 at 1;
              prog_nf in PreH2;
              unfold merge_from_mid_rel;
              prog_nf;
              unfold_loop;
              prog_nf;
              unfold merge_body at 1;
              destruct l2' as [| u l2''];
              prog_nf;
              try rewrite <- app_assoc;
              simpl;
              exact PreH2
              end).
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
          --- dump_pre_spatial. lia.
Qed.

Lemma proof_of_merge_return_wit_1 : merge_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr j (r + 1) l2).
  Intros_p Hlen.
  pose proof (Zlength_nonneg l2).
  assert (Ej : j = r + 1) by lia. subst j.
  sep_apply_l_atomic (IntArray.seg_nil arr (r + 1) l2).
  Intros_p E2. subst l2.
  assert (Ek : k = r + 1) by lia. clear PreH9. subst k. subst i.
  sep_apply_l_atomic (IntArray.seg_nil ret (r + 1) l6).
  Intros_p E6. subst l6.
  Exists l3 (l4 ++ l5).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg arr p (q + 1) (r + 1) l4 l5 ltac:(lia)).
    cancel.
  - dump_pre_spatial.
    unfold merge_from_mid_rel in PreH2 at 1. prog_nf in PreH2.
    unfold_loop in PreH2. prog_nf in PreH2.
    unfold merge_body in PreH2 at 1. prog_nf in PreH2.
    rewrite app_nil_r in PreH2. exact PreH2.
Qed.

Lemma proof_of_mergeSort_safety_wit_1_split_goal_1 : mergeSort_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert ((r - l) ÷ 2 < r - l) by (apply Z.quot_lt_upper_bound; lia).
  lia.
Qed.

Lemma proof_of_mergeSort_safety_wit_1_split_goal_2 : mergeSort_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (0 <= (r - l) ÷ 2) by (apply Z.quot_le_lower_bound; lia).
  lia.
Qed.

Lemma proof_of_mergeSort_safety_wit_1 : mergeSort_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergeSort_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_mergeSort_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_mergeSort_entail_wit_1 : mergeSort_entail_wit_1.
Proof.
LLM_pre_process ltac:(int_auto).
  prop_apply (IntArray.seg_Zlength arr l (r + 1) s1).
  Intros.
  Exists (sublist 0 (l + (r - l) ÷ 2 + 1 - l) s1).
  Exists (sublist (l + (r - l) ÷ 2 + 1 - l) (r + 1 - l) s1).
  repeat (split_pure_spatial || split_pures).
  + sep_apply_l_atomic (IntArray.seg_split_to_seg arr l (l + (r - l) ÷ 2 + 1) (r + 1) s1).
    - dump_pre_spatial.
      assert (0 <= (r - l) ÷ 2).
      { apply Z.quot_le_lower_bound; try lia. }
      assert ((r - l) ÷ 2 < r - l).
      { apply Z.quot_lt_upper_bound; try lia. }
      lia.
    - sep_apply_l_atomic (IntArray.seg_split_to_seg ret l (l + (r - l) ÷ 2 + 1) (r + 1) s1).
      * dump_pre_spatial.
        assert (0 <= (r - l) ÷ 2).
        { apply Z.quot_le_lower_bound; try lia. }
        assert ((r - l) ÷ 2 < r - l).
        { apply Z.quot_lt_upper_bound; try lia. }
        lia.
      * cancel.
  + dump_pre_spatial.
    rewrite (gmergesortrec_unfold s1) in PreH2.
    unfold gmergesortrec_f in PreH2.
    prog_nf in PreH2.
    apply safeExec_choice_r in PreH2.
    safe_step PreH2.
    * prove_by_one_abs_step ((sublist 0 (l + (r - l) ÷ 2 + 1 - l) s1),
        (sublist (l + (r - l) ÷ 2 + 1 - l) (r + 1 - l) s1)).
      unfold ext_split.
      apply hseval_stateless_ret.
      rewrite <- (sublist_self s1 (Zlength s1)) at 1 by reflexivity.
      rewrite (sublist_split 0 (Zlength s1)
        (l + (r - l) ÷ 2 + 1 - l) s1).
      2: {
        assert (0 <= (r - l) ÷ 2).
        { apply Z.quot_le_lower_bound; try lia. }
        lia.
      }
      2: {
        assert ((r - l) ÷ 2 < r - l).
        { apply Z.quot_lt_upper_bound; try lia. }
        match goal with
        | Hlen: Zlength s1 = _ |- _ => rewrite Hlen
        end.
        lia.
      }
      match goal with
      | Hlen: Zlength s1 = _ |- _ => rewrite Hlen
      end.
      apply Permutation_refl.
    * match goal with
      | Hlen: Zlength s1 = _ |- _ => rewrite Hlen
      end.
      lia.
  + dump_pre_spatial. exact PreH3.
  + dump_pre_spatial. exact PreH4.
  + dump_pre_spatial. exact PreH5.
  + dump_pre_spatial. exact PreH1.
  + dump_pre_spatial.
    assert (0 <= (r - l) ÷ 2).
    { apply Z.quot_le_lower_bound; try lia. }
    lia.
  + dump_pre_spatial.
    assert ((r - l) ÷ 2 < r - l).
    { apply Z.quot_lt_upper_bound; try lia. }
    lia.
Qed.

Lemma proof_of_mergeSort_entail_wit_2_split_goal_1 : mergeSort_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mergeSort_entail_wit_2 : mergeSort_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mergeSort_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_mergeSort_entail_wit_3_split_goal_1 : mergeSort_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mergeSort_entail_wit_3 : mergeSort_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mergeSort_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_mergeSort_return_wit_2_split_goal_1 : mergeSort_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_mergeSort_return_wit_2 : mergeSort_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength arr l (r + 1) s1).
  Intros_p Hlen.
  assert (Hone : Zlength s1 = 1) by lia.
  Exists s1 s1.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite (gmergesortrec_unfold s1) in PreH2.
    unfold gmergesortrec_f in PreH2 at 1. prog_nf in PreH2.
    safe_choice_l PreH2.
    eapply highstependret_derive with (P' := fun _ => ATrue); [|exact PreH2].
    apply hseval_stateless_ret.
    split; [apply Permutation_refl|].
    destruct s1 as [|a t]; [rewrite Zlength_nil in Hone; lia|].
    destruct t as [|b t]; [simpl; auto|].
    rewrite !Zlength_cons in Hone. pose proof (Zlength_nonneg t). lia.
Qed.

Lemma proof_of_mergeSort_low_level_spec_entail_low_level_spec_aux : mergeSort_low_level_spec_entail_low_level_spec_aux.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l0 (fun a => weakestpre (c a) X).
  split_pure_spatial.
  - cancel (IntArray.seg arr l (r + 1) l0).
    cancel (IntArray.seg ret l (r + 1) l0).
    apply derivable1_wand_sepcon_adjoint.
    Intros s2 s3.
    Exists s2 s3.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold applyf.
      match goal with Hret : safeExec ATrue (return s2) _ |- _ =>
        unfold safeExec, safe in Hret |- *;
        setoid_rewrite wp_ret in Hret; exact Hret
      end.
  - split_pures; dump_pre_spatial; try lia.
    match goal with Hbind : safeExec ATrue (bind _ _) X |- _ =>
      unfold safeExec, safe in Hbind |- *;
      setoid_rewrite wp_bind in Hbind; exact Hbind
    end.
Qed.

