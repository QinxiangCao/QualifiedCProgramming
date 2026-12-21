From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1090 Require Import P1090_c_program P1090_goal.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1090 Require Import P1090_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1090.P1090_lib.
Local Open Scope sac.

Lemma proof_of_heap_push_entail_wit_1 : heap_push_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst end_.
  destruct (Z.eq_dec size 0) as [-> | Hsize].
  - Right.
    split_pure_spatial.
    + cancel (IntArray.seg heap 1 1 before).
      cancel (IntArray.undef_seg heap 1 10001).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - assert (Hparent : 1 <= (size + 1) ÷ 2 <= size).
    { rewrite Z.quot_div_nonneg by lia.
      pose proof (Z.div_mod (size + 1) 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound (size + 1) 2 ltac:(lia)).
      lia. }
    Left.
    split_pure_spatial.
    + cancel (IntArray.seg heap 1 (size + 1) before).
      cancel (IntArray.undef_seg heap (size + 1) 10001).
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_heap_push_entail_wit_2_1 : heap_push_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hquot : i ÷ 2 = i / 2) by (apply Z.quot_div_nonneg; lia).
  rewrite Hquot in *.
  set (p := i / 2) in *.
  set (v := Znth (p - 1) before 0) in *.
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1 + 1) (before ++ v :: nil)).
  Intros_p Hlen.
  rewrite Zlength_app_cons in Hlen.
  assert (Hbefore : Zlength before = i - 1) by lia.
  set (stored := before ++ v :: nil) in *.
  assert (Hstored : Zlength stored = i) by (unfold stored; rewrite Zlength_app_cons; lia).
  assert (Hp : 1 <= p < i) by lia.
  assert (Hread : Znth (p - 1) stored 0 = v).
  { unfold stored, v. apply app_Znth1. lia. }
  assert (Hwrite : replace_Znth (i - 1) v stored = stored).
  { unfold stored. rewrite <- Hbefore. apply fruit_append_last__heap_up_swap. }
  assert (Hinsert : replace_Znth (i - 1) weight stored = before ++ weight :: nil).
  { unfold stored. rewrite <- Hbefore. apply fruit_append_last__heap_up_swap. }
  assert (Hheap : FruitHeapUp (replace_Znth (i - 1) weight stored) i).
  { rewrite Hinsert. replace i with (Zlength before + 1) by lia.
    now apply fruit_up_append__heap_up_swap. }
  pose proof (fruit_up_swap__heap_up_swap stored i weight ltac:(lia)) as Hswap.
  cbv zeta in Hswap. fold p in Hswap. rewrite Hread, Hwrite, Hinsert in Hswap.
  rewrite Hinsert in Hheap. specialize (Hswap ltac:(lia) Hheap).
  destruct Hswap as [Hheap_new Hperm_swap].
  set (candidate := replace_Znth (p - 1) weight stored) in *.
  assert (Hperm : Permutation (weight :: before) candidate).
  { eapply Permutation_trans; [apply Permutation_cons_append | exact Hperm_swap]. }
  destruct (Z.eq_dec p 1) as [Heq | Hneq]; [Right | Left];
    Exists stored candidate; split_pure_spatial.
  all: try solve [
    replace (size + 1 + 1) with (size + 2) by lia;
    cancel (IntArray.seg heap 1 (size + 2) stored);
    cancel (IntArray.undef_seg heap (size + 2) 10001)
  ].
  all: split_pures; dump_pre_spatial; try reflexivity; try assumption; try lia.
  all: rewrite Z.quot_div_nonneg by lia;
    pose proof (fruit_parent_bounds__heap_up_swap p ltac:(lia)); lia.
Qed.

Lemma proof_of_heap_push_entail_wit_2_2 : heap_push_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hquot : i ÷ 2 = i / 2) by (apply Z.quot_div_nonneg; lia).
  rewrite Hquot in *.
  set (p := i / 2) in *.
  set (v := Znth (p - 1) stored 0) in *.
  set (after_store := replace_Znth (i - 1) v stored) in *.
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 2) after_store).
  Intros_p Hlen.
  assert (Hstored : Zlength stored = size + 1).
  { unfold after_store in Hlen. rewrite Zlength_replace_Znth in Hlen. lia. }
  pose proof (fruit_up_swap__heap_up_swap stored i weight ltac:(lia)) as Hswap.
  cbv zeta in Hswap. fold p v after_store in Hswap.
  assert (Hheap : FruitHeapUp (replace_Znth (i - 1) weight stored) i) by (subst; assumption).
  destruct (Hswap ltac:(lia) Hheap) as [Hheap_new Hperm_swap].
  set (after_swap := replace_Znth (p - 1) weight after_store) in *.
  assert (Hperm : Permutation (weight :: before) after_swap).
  { eapply Permutation_trans; [|exact Hperm_swap]. subst; assumption. }
  destruct (Z.eq_dec p 1) as [Heq | Hneq]; [Right | Left];
    Exists after_store after_swap; split_pure_spatial.
  all: try solve [
    cancel (IntArray.seg heap 1 (size + 2) after_store);
    cancel (IntArray.undef_seg heap (size + 2) 10001)
  ].
  all: split_pures; dump_pre_spatial; try reflexivity; try assumption; try lia.
  all: rewrite Z.quot_div_nonneg by lia;
    pose proof (fruit_parent_bounds__heap_up_swap p ltac:(lia)); lia.
Qed.

Lemma proof_of_heap_push_return_wit_1_split_goal_1 : heap_push_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i candidate.
  destruct PreH8 as [Hedges _].
  unfold FruitHeap.
  intros j Hj.
  apply Hedges; lia.
Qed.

Lemma proof_of_heap_push_return_wit_1 : heap_push_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_heap_push_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_heap_push_return_wit_2_split_goal_1 : heap_push_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = 1) by lia.
  subst i.
  cbn in PreH6.
  lia.
Qed.

Lemma proof_of_heap_push_return_wit_2 : heap_push_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_heap_push_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_heap_push_return_wit_3 : heap_push_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1 + 1)
    (before ++ (weight :: nil))).
  Intros_p Hlength.
  rewrite Zlength_app_cons in Hlength.
  assert (Hempty : Zlength before = 0) by lia.
  replace (size + 1 + 1) with (size + 2) by lia.
  Exists (before ++ (weight :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg heap 1 (size + 2) (before ++ (weight :: nil))).
    cancel (IntArray.undef_seg heap (size + 2) 10001).
  - split_pures; dump_pre_spatial.
    + apply heap_append__heap_up_boundary; [assumption | lia].
    + exact (Permutation_app_comm (weight :: nil) before).
Qed.

Lemma proof_of_heap_push_return_wit_4 : heap_push_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1 + 1)
    (before ++ (weight :: nil))).
  Intros_p Hlength.
  rewrite Zlength_app_cons in Hlength.
  assert (Hsize : Zlength before = size) by lia.
  replace (size + 1 + 1) with (size + 2) by lia.
  Exists (before ++ (weight :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg heap 1 (size + 2) (before ++ (weight :: nil))).
    cancel (IntArray.undef_seg heap (size + 2) 10001).
  - split_pures; dump_pre_spatial.
    + apply heap_append__heap_up_boundary; [assumption | intros].
      rewrite Hsize.
      replace (size + 1) with i by lia.
      rewrite <- Z.quot_div_nonneg by lia.
      assumption.
    + exact (Permutation_app_comm (weight :: nil) before).
Qed.

Lemma proof_of_heap_push_return_wit_5_split_goal_1 : heap_push_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst candidate.
  destruct PreH10 as [Hedges _].
  unfold FruitHeap.
  intros j Hj.
  destruct (Z.eq_dec j i) as [-> | Hneq].
  - rewrite Zlength_replace_Znth in Hj.
    assert (Hparent : 1 <= i / 2 < i).
    { pose proof (Z.div_mod i 2 ltac:(lia)).
      pose proof (Z.mod_pos_bound i 2 ltac:(lia)).
      lia. }
    rewrite Znth_replace_Znth_Diff by lia.
    rewrite Znth_replace_Znth_Same by lia.
    rewrite <- Z.quot_div_nonneg by lia.
    exact PreH1.
  - apply Hedges; assumption.
Qed.

Lemma proof_of_heap_push_return_wit_5 : heap_push_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_heap_push_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_heap_pop_entail_wit_1 : heap_pop_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst end_.
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1) before).
  Intros_p Hlength.
  assert (Hz : Zlength before = size) by lia.
  pose proof (fruit_heap_initial_down__heap_pop_initial_and_leaf before ltac:(lia) ltac:(assumption)) as Hdown.
  pose proof (fruit_heap_initial_permutation__heap_pop_initial_and_leaf before ltac:(lia)) as Hperm.
  pose proof (fruit_heap_root_minimum__heap_pop_initial_and_leaf before ltac:(lia) ltac:(assumption)) as Hmin.
  rewrite Hz in Hdown, Hperm.
  Right.
  Exists before (sublist 0 (size - 1) (replace_Znth 0 (Znth (size - 1) before 0) before)).
  split_pure_spatial.
  - cancel (IntArray.seg heap 1 (size + 1) before).
    cancel (IntArray.undef_seg heap (size + 1) 10001).
  - split_pures; dump_pre_spatial; try (solve [lia | reflexivity | assumption]).
    unfold FruitHeapRemove. split; assumption.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_1_split_goal_1 : heap_pop_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2 + 1) ->
    Znth ((i * 2 + 1) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; left; split; [lia|].
    replace (2 * i - 1) with (i * 2 - 1) by lia. assumption. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2 + 1) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 1); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_1_split_goal_2 : heap_pop_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2 + 1) ->
    Znth ((i * 2 + 1) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; left; split; [lia|].
    replace (2 * i - 1) with (i * 2 - 1) by lia. assumption. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2 + 1) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 1); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_1 : heap_pop_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_2_split_goal_1 : heap_pop_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2 + 1) ->
    Znth ((i * 2 + 1) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; left; split; [lia|].
    replace (2 * i - 1) with (i * 2 - 1) by lia. assumption. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2 + 1) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 1); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_2_split_goal_2 : heap_pop_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2 + 1) ->
    Znth ((i * 2 + 1) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; left; split; [lia|].
    replace (2 * i - 1) with (i * 2 - 1) by lia. assumption. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2 + 1) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 1); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_2 : heap_pop_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_3_split_goal_1 : heap_pop_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|left; lia]. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_3_split_goal_2 : heap_pop_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|left; lia]. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_3 : heap_pop_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_3_split_goal_2.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_4_split_goal_1 : heap_pop_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|left; lia]. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_4_split_goal_2 : heap_pop_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|left; lia]. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_4 : heap_pop_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_4_split_goal_2.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_5_split_goal_1 : heap_pop_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|right].
    replace (2 * i + 1 - 1) with (i * 2 + 1 - 1) by lia. lia. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_5_split_goal_2 : heap_pop_entail_wit_2_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|right].
    replace (2 * i + 1 - 1) with (i * 2 + 1 - 1) by lia. lia. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_5 : heap_pop_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_5_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_5_split_goal_2.
Qed.

Lemma proof_of_heap_pop_entail_wit_2_6_split_goal_1 : heap_pop_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|right].
    replace (2 * i + 1 - 1) with (i * 2 + 1 - 1) by lia. lia. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj1 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_6_split_goal_2 : heap_pop_entail_wit_2_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsib : forall j, 2 <= j < size -> j / 2 = i -> j <> (i * 2) ->
    Znth ((i * 2) - 1) stored 0 <= Znth (j - 1) stored 0).
  { apply fruit_pop_child_sibling__heap_down_swap; right; split; [lia|right].
    replace (2 * i + 1 - 1) with (i * 2 + 1 - 1) by lia. lia. }
  pose proof (fruit_pop_down_transition__heap_down_swap
    before stored candidate size i (i * 2) weight minimum
    ltac:(lia) ltac:(lia) ltac:(symmetry; apply Z.div_unique with (r := 0); lia)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) Hsib) as Hnext.
  subst i.
  exact (proj2 Hnext).
Qed.

Lemma proof_of_heap_pop_entail_wit_2_6 : heap_pop_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_heap_pop_entail_wit_2_6_split_goal_1.
  - Goal_apply proof_of_heap_pop_entail_wit_2_6_split_goal_2.
Qed.

Lemma proof_of_heap_pop_return_wit_1 : heap_pop_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst candidate.
  set (updated := replace_Znth (i - 1) weight stored) in *.
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1) updated).
  Intros_p Hlength.
  assert (Hprefix : Zlength (sublist 0 (size - 1) updated) = size - 1)
    by (rewrite Zlength_sublist by lia; lia).
  Exists (sublist 0 (size - 1) updated).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_split_to_seg heap 1 size (size + 1) updated ltac:(lia)).
    replace (size + 1 - 1) with size by lia.
    sep_apply_l_atomic (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) size updated)).
    cancel (IntArray.seg heap 1 size (sublist 0 (size - 1) updated)).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001 ltac:(lia)).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial.
    + eapply fruit_heap_leaf_done__heap_pop_initial_and_leaf; eassumption.
    + assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_2 : heap_pop_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst candidate.
  set (updated := replace_Znth (i - 1) weight stored) in *.
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1) updated).
  Intros_p Hlength.
  assert (Hprefix : Zlength (sublist 0 (size - 1) updated) = size - 1)
    by (rewrite Zlength_sublist by lia; lia).
  Exists (sublist 0 (size - 1) updated).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_split_to_seg heap 1 size (size + 1) updated ltac:(lia)).
    replace (size + 1 - 1) with size by lia.
    sep_apply_l_atomic (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) size updated)).
    cancel (IntArray.seg heap 1 size (sublist 0 (size - 1) updated)).
    sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001 ltac:(lia)).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial.
    + eapply fruit_heap_leaf_done__heap_pop_initial_and_leaf; eassumption.
    + assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_3 : heap_pop_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH12.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH12. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH12.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_4 : heap_pop_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH12.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH12. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH12.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_5 : heap_pop_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH11.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH11. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH11.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_6 : heap_pop_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH11.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH11. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH11.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_7 : heap_pop_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH12.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH12. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH12.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_heap_pop_return_wit_8 : heap_pop_return_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.seg_Zlength heap 1 (size + 1)
    (replace_Znth (i - 1) weight stored)).
  Intros_p Hlength.
  assert (Hstored : Zlength stored = size)
    by (rewrite Zlength_replace_Znth in Hlength; lia).
  assert (Hheap : FruitHeap candidate).
  { rewrite PreH12.
    apply fruit_heap_down_break__heap_pop_break.
    - exact Hstored.
    - lia.
    - intros child [-> | ->] Hchild; lia.
    - rewrite <- PreH12. assumption. }
  Exists candidate.
  split_pure_spatial.
  - rewrite PreH12.
    sep_apply (IntArray.seg_split_to_seg heap 1 size (size + 1)
      (replace_Znth (i - 1) weight stored) ltac:(lia)).
    sep_apply (IntArray.seg_to_undef_seg heap size (size + 1)
      (sublist (size - 1) (size + 1 - 1)
        (replace_Znth (i - 1) weight stored))).
    sep_apply (IntArray.undef_seg_merge_to_undef_seg heap size (size + 1) 10001
      ltac:(lia)).
    cancel (IntArray.seg heap 1 size
      (sublist 0 (size - 1) (replace_Znth (i - 1) weight stored))).
    cancel (IntArray.undef_seg heap size 10001).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_merge_fruits_entail_wit_1 : merge_fruits_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil Z) best.
  replace (0 * sizeof(INT)) with 0 by lia.
  rewrite Z.add_0_r.
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - rewrite (IntArray.seg_empty (&("heap")) 1 1).
    sep_apply_l_atomic (IntArray.undef_full_split_to_undef_seg (&("heap")) 1 10001 ltac:(lia)).
    split_pure_spatial.
    + cancel (IntArray.full weights n input);
      cancel (IntArray.undef_seg (&("heap")) 0 1);
      cancel (IntArray.undef_seg (&("heap")) 1 10001);
      cancel.
    + dump_pre_spatial. lia.
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + unfold FruitHeap. intros j Hrange. rewrite Zlength_nil in Hrange. lia.
    + unfold sublist. simpl. reflexivity.
Qed.

Lemma proof_of_merge_fruits_entail_wit_2 : merge_fruits_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength weights n input); Intros_p Hinput.
  Exists after best.
  replace (size + 1 + 1) with (size + 2) by lia.
  split_pure_spatial.
  - cancel (IntArray.full weights n input);
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) 0 1);
    cancel (IntArray.seg (&("heap") + 0 * sizeof(INT)) 1 (size+2) after);
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) (size+2) 10001).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    rewrite (sublist_split 0 (size+1) size input) by lia.
    rewrite (sublist_single 0 size input) by lia.
    eapply Permutation_trans.
    + apply Permutation_sym, Permutation_cons_append.
    + eapply Permutation_trans; [apply perm_skip; exact PreH14 | exact PreH2].
Qed.

Lemma proof_of_merge_fruits_entail_wit_3 : merge_fruits_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength weights n input); Intros_p Hinput.
  assert (Hsize : size = n) by lia.
  assert (Hperm : Permutation input live).
  { rewrite (sublist_self input size) in PreH12 by lia. exact PreH12. }
  destruct (Z_le_gt_dec 2 size) as [Hmany | Hone].
  - Left. Exists live best.
    split_pure_spatial.
    + cancel (IntArray.full weights n input);
      cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) 0 1);
      cancel (IntArray.seg (&("heap") + 0 * sizeof(INT)) 1 (size+1) live);
      cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) (size+1) 10001).
    + split_pures.
      all: dump_pre_spatial; try assumption; try lia.
      * eapply Permutation_Forall; eauto.
      * unfold HuffmanResidualOptimum. split.
        -- symmetry. apply sum_permutation__removals_bounds. exact Hperm.
        -- exists best. split.
           ++ eapply huffman_optimal_cost_permutation__merge_transition; eauto.
           ++ rewrite Z.add_0_l. assumption.
  - Right.
    replace (0 * sizeof(INT)) with 0 by lia.
    rewrite Z.add_0_r.
    split_pure_spatial.
    + replace (size + 1) with 2 by lia.
      sep_apply_l_atomic (IntArray.seg_to_undef_seg (&("heap")) 1 2 live).
      sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_seg (&("heap")) 0 1 2 ltac:(lia)).
      sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("heap")) 0 2 10001 ltac:(lia)).
      replace (0 * sizeof(INT)) with 0 by lia.
      rewrite Z.add_0_r.
      replace (10001 - 0) with 10001 by lia.
      cancel (IntArray.full weights n input);
      cancel (IntArray.undef_full (&("heap")) 10001).
    + split_pures.
      all: dump_pre_spatial; try lia.
      destruct input as [| w tail].
      { rewrite Zlength_nil in Hinput. lia. }
      destruct tail as [| v tail].
      * pose proof (huffman_singleton_optimal_zero__final_result w best PreH8) as Hz.
        rewrite Hz in PreH8. exact PreH8.
      * rewrite !Zlength_cons in Hinput. pose proof (Zlength_nonneg tail). lia.
Qed.

Lemma proof_of_merge_fruits_entail_wit_4 : merge_fruits_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (size - 1 + 1) with size by lia.
  Exists live after best.
  split_pure_spatial.
  - cancel (IntArray.full weights n input).
    cancel (IntArray.seg (&("heap") + 0 * sizeof(INT)) 1 size after).
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) size 10001).
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) 0 1).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_merge_fruits_entail_wit_5 : merge_fruits_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength weights n input). Intros_p Hlength.
  pose proof (fruit_two_removals_bound input live remaining after cost first retval n
    Hlength PreH4 PreH10 PreH14 PreH15 PreH17 PreH2) as (Hfirst & Hsecond & Hsum).
  replace (size - 1 + 1) with size by lia.
  Exists live remaining after best.
  split_pure_spatial.
  - cancel (IntArray.full weights n input).
    cancel (IntArray.seg (&("heap") + 0 * sizeof(INT)) 1 size after).
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) size 10001).
    cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) 0 1).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_merge_fruits_entail_wit_6 : merge_fruits_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (fruit_residual_after_pair__merge_contraction
    input live remaining rest after cost first second
    PreH14 PreH15 PreH17 PreH18 PreH2 PreH19 PreH20) as (Hpositive & Hresidual).
  destruct (Z.eq_dec size 0) as [-> | Hmore].
  - Right.
    replace (0 * sizeof(INT)) with 0 by lia.
    rewrite Z.add_0_r.
    prop_apply_p (IntArray.seg_Zlength (&("heap")) 1 2 after). Intros_p Hlength.
    assert (Hsingle : Zlength after = 1) by lia.
    pose proof (fruit_singleton_finish__merge_contraction input after
      (cost + (first + second)) best Hsingle Hresidual PreH13)
      as (Hoptimum & Hbest).
    split_pure_spatial.
    + sep_apply (IntArray.seg_to_undef_seg (&("heap")) 1 2 after).
      sep_apply (IntArray.undef_seg_merge_to_undef_seg (&("heap")) 0 1 2 ltac:(lia)).
      sep_apply (IntArray.undef_seg_merge_to_undef_full (&("heap")) 0 2 10001 ltac:(lia)).
      replace (0 * sizeof(INT)) with 0 by lia.
      rewrite Z.add_0_r.
      replace (10001 - 0) with 10001 by lia.
      cancel (IntArray.full weights n input).
      cancel (IntArray.undef_full (&("heap")) 10001).
    + split_pures; dump_pre_spatial; first [assumption | lia].
  - Left.
    Exists after best.
    replace (size + 1 + 1) with (size + 2) by lia.
    split_pure_spatial.
    + cancel (IntArray.full weights n input).
      cancel (IntArray.seg (&("heap") + 0 * sizeof(INT)) 1 (size + 2) after).
      cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) (size + 2) 10001).
      cancel (IntArray.undef_seg (&("heap") + 0 * sizeof(INT)) 0 1).
    + split_pures; dump_pre_spatial; first [assumption | lia].
Qed.
