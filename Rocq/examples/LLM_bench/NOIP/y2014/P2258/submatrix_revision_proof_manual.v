From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Import submatrix_revision_c_program submatrix_revision_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2258 Require Import submatrix_revision_proof_auto.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2258.submatrix_revision_lib.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1_split_goal_1 : abs_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abs_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_abs_return_wit_2_split_goal_1 : abs_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abs_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_10_split_goal_1 : submatrix_columns_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH11 k ltac:(lia)) as Hrow.
  pose proof (PreH11 (k-1) ltac:(lia)) as Hprev.
  pose proof (PreH9 (Znth k rs0 0) x ltac:(lia)) as Hfirst.
  pose proof (PreH9 (Znth (k-1) rs0 0) x ltac:(lia)) as Hsecond.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_10_split_goal_2 : submatrix_columns_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH11 k ltac:(lia)) as Hrow.
  pose proof (PreH11 (k-1) ltac:(lia)) as Hprev.
  pose proof (PreH9 (Znth k rs0 0) x ltac:(lia)) as Hfirst.
  pose proof (PreH9 (Znth (k-1) rs0 0) x ltac:(lia)) as Hsecond.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_10 : submatrix_columns_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_11_split_goal_1 : submatrix_columns_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 k ltac:(lia)) as Hrow.
  pose proof (PreH12 (k-1) ltac:(lia)) as Hprev.
  pose proof (PreH10 (Znth k rs0 0) x ltac:(lia)) as Hfirst.
  pose proof (PreH10 (Znth (k-1) rs0 0) x ltac:(lia)) as Hsecond.
  assert (Habs : Z.abs (first_value - Znth x (Znth (Znth (k-1) rs0 0) g inhabitant) 0) <= 999).
  { apply Z.abs_le. lia. }
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_11_split_goal_2 : submatrix_columns_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_submatrix_columns_safety_wit_11 : submatrix_columns_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_25_split_goal_1 : submatrix_columns_safety_wit_25_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH11 k ltac:(lia)) as Hrow.
  pose proof (PreH9 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH9 (Znth k rs0 0) y ltac:(lia)) as Hright.
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_25_split_goal_2 : submatrix_columns_safety_wit_25_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH11 k ltac:(lia)) as Hrow.
  pose proof (PreH9 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH9 (Znth k rs0 0) y ltac:(lia)) as Hright.
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_25 : submatrix_columns_safety_wit_25.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_25_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_25_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_26_split_goal_1 : submatrix_columns_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH12 k ltac:(lia)) as Hrow.
  pose proof (PreH10 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH10 (Znth k rs0 0) y ltac:(lia)) as Hright.
  assert (Habs : -999 <= first_value - Znth y (Znth (Znth k rs0 0) g inhabitant) 0 <= 999) by lia.
  assert (Hret : 0 <= retval <= 999).
  { rewrite PreH1. split; [apply Z.abs_nonneg | apply Z.abs_le; lia]. }
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_26_split_goal_2 : submatrix_columns_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_submatrix_columns_safety_wit_26 : submatrix_columns_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_41_split_goal_1 : submatrix_columns_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (k-1) x ltac:(left; lia)) as [[Hdlo Hdhi] Hsemantic].
  pose proof (PreH21 y ltac:(lia)) as [[Hveq Hvlo] Hvhi].
  pose proof (PreH22 x y ltac:(lia)) as [[Hheq Hhlo] Hhhi].
  dump_pre_spatial.
  cbv [Int.max_signed Int.min_signed Int.half_modulus Int.modulus Int.wordsize].
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_41_split_goal_2 : submatrix_columns_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (k-1) x ltac:(left; lia)) as [[Hdlo Hdhi] Hsemantic].
  pose proof (PreH21 y ltac:(lia)) as [[Hveq Hvlo] Hvhi].
  pose proof (PreH22 x y ltac:(lia)) as [[Hheq Hhlo] Hhhi].
  dump_pre_spatial.
  cbv [Int.max_signed Int.min_signed Int.half_modulus Int.modulus Int.wordsize].
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_41 : submatrix_columns_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_41_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_42_split_goal_1 : submatrix_columns_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (k-1) x ltac:(left; lia)) as [[Hdlo Hdhi] Hsemantic].
  pose proof (PreH21 y ltac:(lia)) as [[Hveq Hvlo] Hvhi].
  pose proof (PreH22 x y ltac:(lia)) as [[Hheq Hhlo] Hhhi].
  dump_pre_spatial.
  cbv [Int.max_signed Int.min_signed Int.half_modulus Int.modulus Int.wordsize].
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_42_split_goal_2 : submatrix_columns_safety_wit_42_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH23 (k-1) x ltac:(left; lia)) as [[Hdlo Hdhi] Hsemantic].
  pose proof (PreH21 y ltac:(lia)) as [[Hveq Hvlo] Hvhi].
  pose proof (PreH22 x y ltac:(lia)) as [[Hheq Hhlo] Hhhi].
  dump_pre_spatial.
  cbv [Int.max_signed Int.min_signed Int.half_modulus Int.modulus Int.wordsize].
  lia.
Qed.

Lemma proof_of_submatrix_columns_safety_wit_42 : submatrix_columns_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_safety_wit_42_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_safety_wit_42_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_1_split_goal_1 : submatrix_columns_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: auto.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_1 : submatrix_columns_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_1 : submatrix_columns_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_2 : submatrix_columns_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_3 : submatrix_columns_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_4 : submatrix_columns_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_5 : submatrix_columns_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2_split_goal_6 : submatrix_columns_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: rewrite vertical_initial__vertical_boundaries; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_2 : submatrix_columns_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_submatrix_columns_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_3_split_goal_spatial : submatrix_columns_entail_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : 0 <= Znth k rs0 0 < n) by (apply PreH18; lia).
  replace (a + (Znth k rs0 0 * m + x) * sizeof(INT))
    with (a + Znth k rs0 0 * m * sizeof(INT) + x * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (a + Znth k rs0 0 * m * sizeof(INT)) x m
    (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)
    (Znth (Znth k rs0 0) g inhabitant)).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth.
    pose proof (IntArray2.missing_i_merge_to_full a (Znth k rs0 0) n m g
      (Znth (Znth k rs0 0) g inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full (IntArray2.row_addr a m (Znth k rs0 0)) m
      (Znth (Znth k rs0 0) g inhabitant)) with
      (IntArray.full (a + Znth k rs0 0 * m * sizeof(INT)) m
      (Znth (Znth k rs0 0) g inhabitant)) in Hmerge.
    sep_apply_l_atomic Hmerge.
    + dump_pre_spatial. exact Hrow.
    + rewrite replace_Znth_Znth. cancel.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_3 : submatrix_columns_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_1 : submatrix_columns_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).  pose proof (PreH18 k ltac:(lia)) as Hrow.
  pose proof (PreH18 (k-1) ltac:(lia)) as Hprev.
  pose proof (PreH16 (Znth k rs0 0) x ltac:(lia)) as Hcell.
  pose proof (PreH16 (Znth (k-1) rs0 0) x ltac:(lia)) as Hcellprev.
  assert (Habs : Z.abs (Znth x (Znth (Znth k rs0 0) g inhabitant) 0 -
    Znth x (Znth (Znth (k-1) rs0 0) g inhabitant) 0) <= 999).
  { apply Z.abs_le. lia. }
  lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_2 : submatrix_columns_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).  pose proof (Z.abs_nonneg (Znth x (Znth (Znth k rs0 0) g inhabitant) 0 -
    Znth x (Znth (Znth (k-1) rs0 0) g inhabitant) 0)).
  lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_3 : submatrix_columns_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25, PreH7, PreH27.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_4 : submatrix_columns_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25, PreH7, PreH27.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_5 : submatrix_columns_entail_wit_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25, PreH7, PreH27.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_6 : submatrix_columns_entail_wit_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_vertical_step__g07 by lia.
  rewrite <- PreH25, PreH7, PreH27.
  rewrite (Znth_indep g (Znth k rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  rewrite (Znth_indep g (Znth (k-1) rs0 0) (@nil Z) inhabitant)
    by (rewrite PreH28; apply PreH18; lia).
  reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4_split_goal_spatial : submatrix_columns_entail_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrow : 0 <= Znth (k-1) rs0 0 < n) by (apply PreH18; lia).
  replace (a + (Znth (k-1) rs0 0 * m + x) * sizeof(INT))
    with (a + Znth (k-1) rs0 0 * m * sizeof(INT) + x * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full
    (a + Znth (k-1) rs0 0 * m * sizeof(INT)) x m
    (Znth x (Znth (Znth (k-1) rs0 0) g inhabitant) 0)
    (Znth (Znth (k-1) rs0 0) g inhabitant)).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth.
    pose proof (IntArray2.missing_i_merge_to_full a (Znth (k-1) rs0 0) n m g
      (Znth (Znth (k-1) rs0 0) g inhabitant)) as Hmerge.
    change (IntArray2.ElemArray.full (IntArray2.row_addr a m (Znth (k-1) rs0 0)) m
      (Znth (Znth (k-1) rs0 0) g inhabitant)) with
      (IntArray.full (a + Znth (k-1) rs0 0 * m * sizeof(INT)) m
      (Znth (Znth (k-1) rs0 0) g inhabitant)) in Hmerge.
    sep_apply_l_atomic Hmerge.
    + dump_pre_spatial. exact Hrow.
    + rewrite replace_Znth_Znth. cancel.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_4 : submatrix_columns_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_spatial.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_4.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_5.
  - Goal_apply proof_of_submatrix_columns_entail_wit_4_split_goal_6.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_5_split_goal_1 : submatrix_columns_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  assert (Hk : k = r) by lia.
  subst k.
  rewrite Zlength_replace_Znth in PreH3.
  destruct (Z.eq_dec p x) as [Heq | Hneq].
  - subst p. rewrite Znth_replace_Znth_Same by lia.
    repeat split; try assumption; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH23. lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_5 : submatrix_columns_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_6_split_goal_1 : submatrix_columns_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: auto.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_6_split_goal_2 : submatrix_columns_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  all: match goal with
  | H : forall p, 0 <= p < ?x -> _, Hp : 0 <= ?p < ?m |- _ => specialize (H p ltac:(lia)); tauto
  end.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_6 : submatrix_columns_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_7_split_goal_1 : submatrix_columns_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH19. destruct H as [Hrange Hprefix].
  destruct Hprefix as [Hlt | [Heq Hnext]]; repeat split; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_7 : submatrix_columns_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_1 : submatrix_columns_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_2 : submatrix_columns_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_3 : submatrix_columns_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_4 : submatrix_columns_entail_wit_8_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_5 : submatrix_columns_entail_wit_8_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_6 : submatrix_columns_entail_wit_8_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8_split_goal_7 : submatrix_columns_entail_wit_8_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto); rewrite horizontal_zero__g08; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_8 : submatrix_columns_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_3.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_4.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_5.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_6.
  - Goal_apply proof_of_submatrix_columns_entail_wit_8_split_goal_7.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_9_split_goal_spatial : submatrix_columns_entail_wit_9_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (a + (Znth k rs0 0 * m + x) * sizeof(INT))
    with ((a + Znth k rs0 0 * m * sizeof(INT)) + x * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full (a + Znth k rs0 0 * m * sizeof(INT)) x m
    (Znth x (Znth (Znth k rs0 0) g inhabitant) 0)
    (Znth (Znth k rs0 0) g inhabitant)); try (dump_pre_spatial; lia).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr a m (Znth k rs0 0)) m (Znth (Znth k rs0 0) g inhabitant) ** IntArray2.missing_i a (Znth k rs0 0) 0 n m g |-- IntArray2.full a n m g).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full a (Znth k rs0 0) n m g
    (Znth (Znth k rs0 0) g inhabitant)).
  - dump_pre_spatial. apply PreH18. lia.
  - rewrite replace_Znth_Znth. cancel (IntArray2.full a n m g).
Qed.

Lemma proof_of_submatrix_columns_entail_wit_9 : submatrix_columns_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_9_split_goal_spatial.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_1 : submatrix_columns_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. change (Z.abs (first_value - Znth y (Znth (Znth k rs0 0) g inhabitant) 0)) with (Zabs (first_value - Znth y (Znth (Znth k rs0 0) g inhabitant) 0)).
  rewrite <- PreH7.
  pose proof (PreH18 k ltac:(lia)) as Hrow.
  pose proof (PreH16 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH16 (Znth k rs0 0) y ltac:(lia)) as Hright.
  assert (0 <= retval <= 999) as Habs.
  { rewrite PreH7, PreH29.
    change (0 <= Z.abs (Znth x (Znth (Znth k rs0 0) g inhabitant) 0 - Znth y (Znth (Znth k rs0 0) g inhabitant) 0) <= 999).
    split; [apply Z.abs_nonneg|apply Z.abs_le; lia]. }
  lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_2 : submatrix_columns_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. change (Z.abs (first_value - Znth y (Znth (Znth k rs0 0) g inhabitant) 0)) with (Zabs (first_value - Znth y (Znth (Znth k rs0 0) g inhabitant) 0)).
  rewrite <- PreH7.
  pose proof (PreH18 k ltac:(lia)) as Hrow.
  pose proof (PreH16 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH16 (Znth k rs0 0) y ltac:(lia)) as Hright.
  assert (0 <= retval <= 999) as Habs.
  { rewrite PreH7, PreH29.
    change (0 <= Z.abs (Znth x (Znth (Znth k rs0 0) g inhabitant) 0 - Znth y (Znth (Znth k rs0 0) g inhabitant) 0) <= 999).
    split; [apply Z.abs_nonneg|apply Z.abs_le; lia]. }
  lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_3 : submatrix_columns_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_4 : submatrix_columns_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_5 : submatrix_columns_entail_wit_10_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_6 : submatrix_columns_entail_wit_10_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_7 : submatrix_columns_entail_wit_10_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite submatrix_horizontal_step__g09 by lia.
  rewrite <- PreH26.
  rewrite (Znth_indep g (Znth k rs0 0) nil inhabitant) by (pose proof (PreH18 k ltac:(lia)); lia).
  rewrite <- PreH29. rewrite <- PreH7. reflexivity.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10_split_goal_spatial : submatrix_columns_entail_wit_10_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (a + (Znth k rs0 0 * m + y) * sizeof(INT))
    with ((a + Znth k rs0 0 * m * sizeof(INT)) + y * sizeof(INT)) by ring.
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full (a + Znth k rs0 0 * m * sizeof(INT)) y m
    (Znth y (Znth (Znth k rs0 0) g inhabitant) 0)
    (Znth (Znth k rs0 0) g inhabitant)); try (dump_pre_spatial; lia).
  rewrite replace_Znth_Znth.
  change (IntArray2.ElemArray.full (IntArray2.row_addr a m (Znth k rs0 0)) m (Znth (Znth k rs0 0) g inhabitant) ** IntArray2.missing_i a (Znth k rs0 0) 0 n m g |-- IntArray2.full a n m g).
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full a (Znth k rs0 0) n m g
    (Znth (Znth k rs0 0) g inhabitant)).
  - dump_pre_spatial. apply PreH18. lia.
  - rewrite replace_Znth_Znth. cancel (IntArray2.full a n m g).
Qed.

Lemma proof_of_submatrix_columns_entail_wit_10 : submatrix_columns_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_spatial.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_4.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_5.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_6.
  - Goal_apply proof_of_submatrix_columns_entail_wit_10_split_goal_7.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_11_split_goal_1 : submatrix_columns_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec p x) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    rewrite Zlength_replace_Znth. apply PreH29. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH29. assumption.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_11_split_goal_2 : submatrix_columns_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH28.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_11_split_goal_3 : submatrix_columns_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hkr : k = r) by lia. subst k.
  pose proof (submatrix_horizontal_store__g09 g rs0 hh inhabitant m 16 r x y sum_2
    PreH8 PreH28 PreH29 ltac:(lia) PreH18 PreH23 ltac:(lia)
    ltac:(intros pp qq Hpq; specialize (PreH25 pp qq ltac:(tauto)); tauto))
    as (Hlen & Hrows & Hprefix).
  specialize (Hprefix p q ltac:(tauto)). tauto.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_11 : submatrix_columns_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_submatrix_columns_entail_wit_11_split_goal_3.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_12_split_goal_1 : submatrix_columns_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (apply PreH21; lia).
Qed.

Lemma proof_of_submatrix_columns_entail_wit_12 : submatrix_columns_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_12_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_13_split_goal_1 : submatrix_columns_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColumnTable. intros j y Hdom. exfalso. lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_13_split_goal_2 : submatrix_columns_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH19. lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_13 : submatrix_columns_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_13_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_14_split_goal_1 : submatrix_columns_entail_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3.
  unfold ColumnTable in *.
  intros k y Hky.
  assert (k = 1 /\ 0 <= y < x + 1) as Hrange by lia.
  destruct Hrange as [Hk Hy]. subst k.
  replace (1 * m + y) with (m + y) by lia.
  destruct (Z.eq_dec y x) as [Heq|Hneq].
  - subst y. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH18 x ltac:(lia)) as [[He Hv0] Hv1].
    split; [lia|].
    rewrite He, <- PreH1.
    apply submatrix_single_column__g10; [lia|].
    rewrite PreH1. lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH20 1 y ltac:(lia)).
    replace (1 * m + y) with (m + y) in PreH20 by lia.
    exact PreH20.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_14 : submatrix_columns_entail_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_14_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_15_split_goal_1 : submatrix_columns_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColumnTable in *.
  intros k y Hky.
  apply PreH20. lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_15 : submatrix_columns_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_15_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_17_split_goal_1 : submatrix_columns_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColumnPredecessorMinimum. apply MaxMin.min_default_default. intros a H; lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_17 : submatrix_columns_entail_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_17_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_18_1_split_goal_1 : submatrix_columns_entail_wit_18_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 y ltac:(lia)) as [[HV HV0] HVmax].
  pose proof (PreH26 x y ltac:(lia)) as [[HH HH0] HHmax].
  pose proof (submatrix_predecessor_extend__g11 g rs0 dd m k y x best PreH21 PreH28) as Hnext.
  rewrite PreH1, <- HH, <- HV in Hnext.
  rewrite Z.min_r in Hnext by lia. exact Hnext.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_18_1_split_goal_2 : submatrix_columns_entail_wit_18_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 y ltac:(lia)) as [[HV HV0] HVmax].
  pose proof (PreH26 x y ltac:(lia)) as [[HH HH0] HHmax].
  pose proof (proj1 (PreH27 (k-1) x ltac:(left; lia))) as Hdd.
  lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_18_1 : submatrix_columns_entail_wit_18_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_18_1_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_18_1_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_18_2_split_goal_1 : submatrix_columns_entail_wit_18_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH25 y ltac:(lia)) as [[HV HV0] HVmax].
  pose proof (PreH26 x y ltac:(lia)) as [[HH HH0] HHmax].
  pose proof (submatrix_predecessor_extend__g11 g rs0 dd m k y x best PreH21 PreH28) as Hnext.
  rewrite PreH1, <- HH, <- HV in Hnext.
  rewrite Z.min_l in Hnext by lia. exact Hnext.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_18_2 : submatrix_columns_entail_wit_18_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_18_2_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_19_split_goal_1 : submatrix_columns_entail_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = y) as E by lia.
  subst x.
  eapply submatrix_table_write__g01.
  - rewrite Zlength_replace_Znth in PreH3. exact PreH3.
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH26.
  - eapply submatrix_ending_recurrence__g01.
    + lia.
    + lia.
    + intros x Hx. rewrite PreH2.
      pose proof (PreH25 x y ltac:(lia)) as [[Heq Hlo] Hhi].
      lia.
    + rewrite PreH2.
      pose proof (PreH24 y ltac:(lia)) as [[Heq Hlo] Hhi].
      lia.
    + exact PreH26.
    + exact PreH27.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_19 : submatrix_columns_entail_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_19_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_20_split_goal_1 : submatrix_columns_entail_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColumnTable in *.
  intros j z [[Hj Hz]|[Hj Hz]].
  - destruct (Z_lt_dec j k) as [Hlt|Hge].
    + apply PreH24. left. lia.
    + apply PreH24. right. lia.
  - lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_20 : submatrix_columns_entail_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_20_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_21_split_goal_1 : submatrix_columns_entail_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColumnAnswerMinimum.
  apply MaxMin.min_default_default. intros y Hy. lia.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_21_split_goal_2 : submatrix_columns_entail_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (k = c + 1) by lia.
  subst k. assumption.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_21 : submatrix_columns_entail_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_21_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_21_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_22_1_split_goal_1 : submatrix_columns_entail_wit_22_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (submatrix_answer_extend__g12 dd m c x answer ltac:(lia) ltac:(assumption)) as Hextend.
  rewrite Z.min_r in Hextend by lia. exact Hextend.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_22_1_split_goal_2 : submatrix_columns_entail_wit_22_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : ColumnTable _ _ _ _ _ _ |- _ =>
    pose proof (H c x ltac:(left; lia)) as Hcell
  end.
  tauto.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_22_1 : submatrix_columns_entail_wit_22_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_22_1_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_entail_wit_22_1_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_22_2_split_goal_1 : submatrix_columns_entail_wit_22_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (submatrix_answer_extend__g12 dd m c x answer ltac:(lia) ltac:(assumption)) as Hextend.
  rewrite Z.min_l in Hextend by lia. exact Hextend.
Qed.

Lemma proof_of_submatrix_columns_entail_wit_22_2 : submatrix_columns_entail_wit_22_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_entail_wit_22_2_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_return_wit_1_split_goal_1 : submatrix_columns_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x = m) by lia. subst x.
  assert (Hcell : forall i j, 0 <= i < n -> 0 <= j < m ->
    1 <= Znth j (Znth i g (@nil Z)) 0 <= 1000).
  { intros i j Hi Hj.
    rewrite <- (Znth_indep g i inhabitant (@nil Z) ltac:(lia)).
    apply PreH13. lia. }
  pose proof (submatrix_column_min_flatten__g03 g rs0 dd n m r c answer
    ltac:(lia) PreH6 ltac:(lia) PreH8 PreH3 PreH15 Hcell PreH21 PreH22) as Hmin.
  exact (proj2 Hmin).
Qed.

Lemma proof_of_submatrix_columns_return_wit_1_split_goal_2 : submatrix_columns_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : x = m) by lia. subst x.
  assert (Hcell : forall i j, 0 <= i < n -> 0 <= j < m ->
    1 <= Znth j (Znth i g (@nil Z)) 0 <= 1000).
  { intros i j Hi Hj.
    rewrite <- (Znth_indep g i inhabitant (@nil Z) ltac:(lia)).
    apply PreH13. lia. }
  pose proof (submatrix_column_min_flatten__g03 g rs0 dd n m r c answer
    ltac:(lia) PreH6 ltac:(lia) PreH8 PreH3 PreH15 Hcell PreH21 PreH22) as Hmin.
  exact (proj1 Hmin).
Qed.

Lemma proof_of_submatrix_columns_return_wit_1 : submatrix_columns_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_return_wit_1_split_goal_1.
  - Goal_apply proof_of_submatrix_columns_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_submatrix_columns_partial_solve_wit_5_pure_split_goal_1 : submatrix_columns_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH31 k ltac:(lia)) as Hrow.
  pose proof (PreH31 (k-1) ltac:(lia)) as Hprev.
  pose proof (PreH29 (Znth k rs0 0) x ltac:(lia)) as Hfirst.
  pose proof (PreH29 (Znth (k-1) rs0 0) x ltac:(lia)) as Hsecond.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_submatrix_columns_partial_solve_wit_5_pure : submatrix_columns_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_submatrix_columns_partial_solve_wit_11_pure_split_goal_1 : submatrix_columns_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 k ltac:(lia)) as Hrow.
  pose proof (PreH31 (Znth k rs0 0) x ltac:(lia)) as Hleft.
  pose proof (PreH31 (Znth k rs0 0) y ltac:(lia)) as Hright.
  lia.
Qed.

Lemma proof_of_submatrix_columns_partial_solve_wit_11_pure : submatrix_columns_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_columns_partial_solve_wit_11_pure_split_goal_1.
Qed.

Lemma proof_of_submatrix_entail_wit_1_split_goal_1 : submatrix_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); firstorder.
Qed.

Lemma proof_of_submatrix_entail_wit_1 : submatrix_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_submatrix_entail_wit_2_split_goal_1 : submatrix_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH3.
  destruct (Z.eq_dec p k) as [Heq|Hneq].
  - subst p. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH16; lia.
Qed.

Lemma proof_of_submatrix_entail_wit_2 : submatrix_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_submatrix_entail_wit_3 : submatrix_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength rows r rs).
  Intros_p Hrslen.
  assert (Hkr : k = r) by lia.
  pose proof (submatrix_initial_frontier__g13 g rs n m r c
    Hrslen PreH7 ltac:(intros; apply PreH13; lia)) as [Hinc [Hrb Hmin]].
  Left.
  Exists rs vv hh dd k 1000000 1.
  split_pure_spatial.
  - cancel (IntArray.full rows r rs).
    cancel (IntArray.full dp 272 dd).
    cancel (IntArray.full vertical m vv).
    cancel (IntArray2.full a n m g).
    cancel (IntArray2.full horizontal m 16 hh).
    cancel (( &( "a" )) # Ptr |-> a).
    cancel (( &( "n" )) # Int |-> n).
    cancel (( &( "m" )) # Int |-> m).
    cancel (( &( "r" )) # Int |-> r).
    cancel (( &( "c" )) # Int |-> c).
    cancel (( &( "rows" )) # Ptr |-> rows).
    cancel (( &( "vertical" )) # Ptr |-> vertical).
    cancel (( &( "horizontal" )) # Ptr |-> horizontal).
    cancel (( &( "dp" )) # Ptr |-> dp).
    cancel (( &( "k" )) # Int |-> k).
    cancel (( &( "answer" )) # Int |-> 1000000).
    cancel (( &( "more" )) # Int |-> 1).
  - split_pures; dump_pre_spatial; try assumption; try lia; try (intros; eauto).
Qed.

Lemma proof_of_submatrix_entail_wit_4_1_split_goal_1 : submatrix_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_submatrix_entail_wit_4_1_split_goal_2 : submatrix_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HB : Forall (fun i => 0 <= i < n) rs).
  { apply (proj2 (Forall_Znth _ 0 rs)). intros i Hi. apply PreH23. lia. }
  pose proof (submatrix_close_frontier__g14 g rs n m r c answer retval PreH3 PreH22 HB PreH28 PreH5 ltac:(lia)) as HC.
  rewrite Z.min_r in HC by lia. exact HC.
Qed.

Lemma proof_of_submatrix_entail_wit_4_1 : submatrix_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_submatrix_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_submatrix_entail_wit_4_2_split_goal_1 : submatrix_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_submatrix_entail_wit_4_2_split_goal_2 : submatrix_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HB : Forall (fun i => 0 <= i < n) rs).
  { apply (proj2 (Forall_Znth _ 0 rs)). intros i Hi. apply PreH23. lia. }
  pose proof (submatrix_close_frontier__g14 g rs n m r c answer retval PreH3 PreH22 HB PreH28 PreH5 ltac:(lia)) as HC.
  rewrite Z.min_l in HC by lia. exact HC.
Qed.

Lemma proof_of_submatrix_entail_wit_4_2 : submatrix_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_submatrix_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_submatrix_entail_wit_5_split_goal_1 : submatrix_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec p pivot) as [Heq|Hneq].
  - subst p. exact PreH4.
  - apply PreH26; lia.
Qed.

Lemma proof_of_submatrix_entail_wit_5 : submatrix_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_submatrix_entail_wit_6 : submatrix_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength rows r (replace_Znth pivot (Znth pivot rs 0+1) rs)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  destruct (submatrix_successor_start__g15 rs n r pivot PreH13 Hlen PreH14 ltac:(lia) PreH2 PreH24) as [Hmono [Hbounds Hsuccessor]].
  Exists rs (replace_Znth pivot (Znth pivot rs 0+1) rs) vv hh dd k pivot (pivot+1) value more answer.
  entailer_with ltac:(eauto; lia).
Qed.

Lemma proof_of_submatrix_entail_wit_7 : submatrix_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (submatrix_successor_fill__g15 old rs n r pivot next_row PreH11 PreH12 PreH24 PreH1) as [Hmono [Hbounds Hsuccessor]].
  Exists old (replace_Znth next_row (Znth (next_row-1) rs 0+1) rs) vv hh dd k pivot (next_row+1) value more answer.
  entailer_with ltac:(eauto; lia).
Qed.

Lemma proof_of_submatrix_entail_wit_8_1 : submatrix_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength rows r rs).
  Intros_p Hlen.
  assert (Hcell : forall p q, 0 <= p < n -> 0 <= q < m ->
    1 <= Znth q (Znth p g nil) 0 <= 1000).
  { intros p q Hp Hq.
    rewrite (Znth_indep g p nil inhabitant) by lia.
    apply PreH11. lia. }
  assert (Hvalid : Forall (fun i => 0 <= i < n) rs).
  { apply (proj2 (Forall_Znth _ 0 rs)). intros i Hi. apply PreH13. lia. }
  assert (Hmax : forall i, 0 <= i < r -> Znth i rs 0 = n-r+i).
  { intros i Hi. apply PreH23. lia. }
  assert (Hspec : SubmatrixSpec g n m r c answer).
  { eapply submatrix_maximal_frontier__g16; try eassumption; lia. }
  Right.
  Exists rs vv hh dd k answer 0.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_submatrix_entail_wit_8_2 : submatrix_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnext : next_row = r) by lia.
  rewrite Hnext in PreH24.
  pose proof (successor_minimum__g02 g old rs n m r c pivot answer PreH24 PreH23) as Hminimum.
  Left.
  Exists rs vv hh dd k answer more.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_submatrix_return_wit_1_split_goal_1 : submatrix_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold SubmatrixSpec, MaxMin.min_value_of_subset, MaxMin.min_object_of_subset in PreH20.
  destruct PreH20 as [[rows cols] [[Hlegal Hleast] Heq]].
  cbn in Hlegal,Heq.
  destruct Hlegal as [Hrl [Hcl [Hri [Hci [Hrv Hcv]]]]].
  rewrite <- Heq.
  eapply (submatrix_global_score_bound__g16 g rows cols n m r c); try eassumption; try lia.
  intros p q Hp Hq.
  rewrite (Znth_indep g p nil inhabitant) by lia.
  apply PreH13. lia.
Qed.

Lemma proof_of_submatrix_return_wit_1 : submatrix_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_submatrix_return_wit_1_split_goal_1.
Qed.
