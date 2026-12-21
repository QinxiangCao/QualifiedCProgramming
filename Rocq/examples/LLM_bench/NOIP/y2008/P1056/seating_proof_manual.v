Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Import seating_goal.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1056 Require Import seating_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1056.seating_lib.
Local Open Scope sac.

Lemma proof_of_seat_counts_safety_wit_38_split_goal_1 : seat_counts_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH29 (y - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_38_split_goal_2 : seat_counts_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH29 (y - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_38 : seat_counts_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_safety_wit_38_split_goal_1.
  - Goal_apply proof_of_seat_counts_safety_wit_38_split_goal_2.
Qed.

Lemma proof_of_seat_counts_safety_wit_40_split_goal_1 : seat_counts_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH29 (q - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_40_split_goal_2 : seat_counts_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH29 (q - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_40 : seat_counts_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_seat_counts_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_seat_counts_safety_wit_48_split_goal_1 : seat_counts_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 (x - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_48_split_goal_2 : seat_counts_safety_wit_48_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 (x - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_48 : seat_counts_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_safety_wit_48_split_goal_1.
  - Goal_apply proof_of_seat_counts_safety_wit_48_split_goal_2.
Qed.

Lemma proof_of_seat_counts_safety_wit_50_split_goal_1 : seat_counts_safety_wit_50_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 (p - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_50_split_goal_2 : seat_counts_safety_wit_50_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH28 (p - 1) ltac:(lia)) as [[Hcount Hnonnegative] Hupper].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_seat_counts_safety_wit_50 : seat_counts_safety_wit_50.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_safety_wit_50_split_goal_1.
  - Goal_apply proof_of_seat_counts_safety_wit_50_split_goal_2.
Qed.

Lemma proof_of_seat_counts_entail_wit_1_split_goal_1 : seat_counts_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_seat_counts_entail_wit_1_split_goal_2 : seat_counts_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_seat_counts_entail_wit_1_split_goal_3 : seat_counts_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  unfold SeatValidPairs in PreH7.
  destruct PreH7 as [_ Hgeo].
  specialize (Hgeo t H).
  tauto.
Qed.

Lemma proof_of_seat_counts_entail_wit_1 : seat_counts_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_seat_counts_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_seat_counts_entail_wit_2_split_goal_1 : seat_counts_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z_lt_dec t i).
  - rewrite app_Znth1 by lia. apply PreH12. lia.
  - assert (t = i) by lia. subst t. rewrite app_Znth2 by lia.
    replace (i - Zlength rs) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_seat_counts_entail_wit_2_split_goal_2 : seat_counts_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_2 : seat_counts_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_seat_counts_entail_wit_3 : seat_counts_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i = m - 1) by lia.
  rewrite Hi in *.
  Exists rs (@nil Z).
  rewrite IntArray.undef_seg_empty.
  rewrite IntArray.seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full row 0 (m - 1) rs).
  replace (row + 0 * sizeof ( INT )) with row by ring.
  rewrite Z.sub_0_r.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg col (n - 1)).
  split_pure_spatial.
  - cancel (IntArray.full pairs (4 * d) ps).
    cancel (IntArray.full row (m - 1) rs).
    cancel (IntArray.undef_seg col 0 (n - 1)).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    all: intros t Ht; lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_4_split_goal_1 : seat_counts_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (Z_lt_dec t i).
  - rewrite app_Znth1 by lia. apply PreH14. lia.
  - assert (t = i) by lia. subst t. rewrite app_Znth2 by lia.
    replace (i - Zlength cs) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.

Lemma proof_of_seat_counts_entail_wit_4_split_goal_2 : seat_counts_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_4 : seat_counts_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_seat_counts_entail_wit_5 : seat_counts_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i = n - 1) by lia.
  rewrite Hi in *.
  Exists rs cs.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full col 0 (n - 1) cs).
  replace (col + 0 * sizeof ( INT )) with col by ring.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full pairs (4 * d) ps).
    cancel (IntArray.full row (m - 1) rs).
    cancel (IntArray.full col (n - 1) cs).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros t Ht. rewrite SeatRowCount_zero__counting_initialization.
      specialize (PreH13 t Ht). lia.
    + intros t Ht. rewrite SeatColCount_zero__counting_initialization.
      specialize (PreH14 t Ht). lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_6 : seat_counts_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH8 i ltac:(lia)) as Hgeo.
  destruct Hgeo as [Hb [[Hx [Hforward|Hbackward]]|[Hy [Hforward|Hbackward]]]].
  - Left. Left. Right.
    Exists rs cs.
    split_pure_spatial.
    + cancel (IntArray.full pairs (4 * d) ps).
      cancel (IntArray.full row (m - 1) rs).
      cancel (IntArray.full col (n - 1) cs).
    +
    split_pures; dump_pre_spatial; try assumption; try reflexivity; tauto.
  - Left. Left. Left.
    Exists rs cs.
    split_pure_spatial.
    + cancel (IntArray.full pairs (4 * d) ps).
      cancel (IntArray.full row (m - 1) rs).
      cancel (IntArray.full col (n - 1) cs).
    +
    split_pures; dump_pre_spatial; try assumption; try reflexivity; tauto.
  - Right.
    Exists rs cs.
    split_pure_spatial.
    + cancel (IntArray.full pairs (4 * d) ps).
      cancel (IntArray.full row (m - 1) rs).
      cancel (IntArray.full col (n - 1) cs).
    +
    split_pures; dump_pre_spatial; try assumption; try reflexivity; tauto.
  - Left. Right.
    Exists rs cs.
    split_pure_spatial.
    + cancel (IntArray.full pairs (4 * d) ps).
      cancel (IntArray.full row (m - 1) rs).
      cancel (IntArray.full col (n - 1) cs).
    +
    split_pures; dump_pre_spatial; try assumption; try reflexivity; tauto.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_1_split_goal_1 : seat_counts_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hbounds : forall t, 0 <= t < n - 1 ->
    0 <= Znth t cs 0 <= i).
  { intros t_index Ht. specialize (PreH29 t_index Ht). lia. }
  pose proof (seat_replace_histogram__histogram_step cs (n-1)
    (y-1) i PreH13 ltac:(lia) Hbounds t H) as [Hdelta [Hlo Hhi]].
  destruct (PreH29 t H) as [[Hold Hnonneg] Hupper].
  split; [split|]; try assumption.
  rewrite Hdelta, Hold.
  unfold SeatColCount.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH15, <- PreH16, <- PreH17.
  rewrite PreH2, Z.eqb_refl.
  rewrite Z.min_l by lia.
  reflexivity.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_1_split_goal_2 : seat_counts_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH28 t H) as [[Hold Hnonneg] Hupper].
  split; [split|]; try lia.
  rewrite Hold.
  unfold SeatRowCount.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16, PreH2, Z.eqb_refl.
  simpl. lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_1_split_goal_3 : seat_counts_entail_wit_7_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_1 : seat_counts_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_7_1_split_goal_2.
  - Goal_apply proof_of_seat_counts_entail_wit_7_1_split_goal_3.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_2_split_goal_1 : seat_counts_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hbounds : forall t, 0 <= t < n - 1 ->
    0 <= Znth t cs 0 <= i).
  { intros t_index Ht. specialize (PreH29 t_index Ht). lia. }
  pose proof (seat_replace_histogram__histogram_step cs (n-1)
    (q-1) i PreH13 ltac:(lia) Hbounds t H) as [Hdelta [Hlo Hhi]].
  destruct (PreH29 t H) as [[Hold Hnonneg] Hupper].
  split; [split|]; try assumption.
  rewrite Hdelta, Hold.
  unfold SeatColCount.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH15, <- PreH16, <- PreH17.
  rewrite PreH2, Z.eqb_refl.
  rewrite Z.min_r by lia.
  reflexivity.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_2_split_goal_2 : seat_counts_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (PreH28 t H) as [[Hold Hnonneg] Hupper].
  split; [split|]; try lia.
  rewrite Hold.
  unfold SeatRowCount.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16, PreH2, Z.eqb_refl.
  simpl. lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_2_split_goal_3 : seat_counts_entail_wit_7_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_2 : seat_counts_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_7_2_split_goal_2.
  - Goal_apply proof_of_seat_counts_entail_wit_7_2_split_goal_3.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_3_split_goal_1 : seat_counts_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH29 t H).
  unfold SeatColCount in *.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16.
  rewrite (proj2 (Z.eqb_neq x p) PreH2). cbn [andb negb].
  intuition lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_3_split_goal_2 : seat_counts_entail_wit_7_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (B : forall t, 0 <= t < m-1 -> 0 <= Znth t rs 0 <= i).
  { intros t_index Ht. specialize (PreH28 t_index Ht). tauto. }
  pose proof (seat_replace_histogram__histogram_step rs (m-1) (x-1) i
    PreH12 ltac:(lia) B t H) as [E Bound].
  specialize (PreH28 t H).
  unfold SeatRowCount in *.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16.
  rewrite (proj2 (Z.eqb_neq x p) PreH2). cbn [andb negb].
  rewrite Z.min_l by lia.
  rewrite E. intuition lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_3_split_goal_3 : seat_counts_entail_wit_7_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_3 : seat_counts_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_7_3_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_7_3_split_goal_2.
  - Goal_apply proof_of_seat_counts_entail_wit_7_3_split_goal_3.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_4_split_goal_1 : seat_counts_entail_wit_7_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH29 t H).
  unfold SeatColCount in *.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16.
  rewrite (proj2 (Z.eqb_neq x p) PreH2). cbn [andb negb].
  intuition lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_4_split_goal_2 : seat_counts_entail_wit_7_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (B : forall t, 0 <= t < m-1 -> 0 <= Znth t rs 0 <= i).
  { intros t_index Ht. specialize (PreH28 t_index Ht). tauto. }
  pose proof (seat_replace_histogram__histogram_step rs (m-1) (p-1) i
    PreH12 ltac:(lia) B t H) as [E Bound].
  specialize (PreH28 t H).
  unfold SeatRowCount in *.
  rewrite seat_count_succ__histogram_step by exact PreH10.
  rewrite <- PreH14, <- PreH16.
  rewrite (proj2 (Z.eqb_neq x p) PreH2). cbn [andb negb].
  rewrite Z.min_r by lia.
  rewrite E. intuition lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_4_split_goal_3 : seat_counts_entail_wit_7_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_seat_counts_entail_wit_7_4 : seat_counts_entail_wit_7_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_entail_wit_7_4_split_goal_1.
  - Goal_apply proof_of_seat_counts_entail_wit_7_4_split_goal_2.
  - Goal_apply proof_of_seat_counts_entail_wit_7_4_split_goal_3.
Qed.

Lemma proof_of_seat_counts_return_wit_1_split_goal_1 : seat_counts_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = d) by lia.
  subst i.
  apply PreH14; assumption.
Qed.

Lemma proof_of_seat_counts_return_wit_1_split_goal_2 : seat_counts_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = d) by lia.
  subst i.
  apply PreH13; assumption.
Qed.

Lemma proof_of_seat_counts_return_wit_1 : seat_counts_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_counts_return_wit_1_split_goal_1.
  - Goal_apply proof_of_seat_counts_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_seat_select_entail_wit_1_split_goal_1 : seat_select_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_seat_select_entail_wit_1_split_goal_2 : seat_select_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_seat_select_entail_wit_1 : seat_select_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_select_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_seat_select_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_seat_select_entail_wit_2_split_goal_1 : seat_select_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  all: unfold SeatRank; symmetry; apply sum_Z_range_empty; lia.
Qed.

Lemma proof_of_seat_select_entail_wit_2 : seat_select_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_select_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_seat_select_entail_wit_3_1_split_goal_1 : seat_select_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite seat_rank_succ__rank_step by lia.
  assert (Hg : Z.gtb (Znth j scores 0) (Znth i scores 0) = true) by (rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
  rewrite Hg. simpl. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_3_1 : seat_select_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_select_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_seat_select_entail_wit_3_2_split_goal_1 : seat_select_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite seat_rank_succ__rank_step by lia.
  assert (Hg : Z.gtb (Znth j scores 0) (Znth i scores 0) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  assert (He : Z.eqb (Znth j scores 0) (Znth i scores 0) = true) by (apply Z.eqb_eq; assumption).
  assert (Hl : Z.ltb j i = true) by (apply Z.ltb_lt; lia).
  rewrite Hg, He, Hl. simpl. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_3_2 : seat_select_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_select_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_seat_select_entail_wit_3_3_split_goal_1 : seat_select_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite seat_rank_succ__rank_step by lia.
  assert (Hg : Z.gtb (Znth j scores 0) (Znth i scores 0) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  assert (He : Z.eqb (Znth j scores 0) (Znth i scores 0) = false) by (apply Z.eqb_neq; assumption).
  rewrite Hg, He. simpl. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_3_3 : seat_select_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_select_entail_wit_3_3_split_goal_1.
Qed.

Lemma proof_of_seat_select_entail_wit_3_4_split_goal_1 : seat_select_entail_wit_3_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite seat_rank_succ__rank_step by lia.
  assert (Hg : Z.gtb (Znth j scores 0) (Znth i scores 0) = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
  assert (He : Z.eqb (Znth j scores 0) (Znth i scores 0) = true) by (apply Z.eqb_eq; assumption).
  assert (Hl : Z.ltb j i = false) by (apply Z.ltb_ge; lia).
  rewrite Hg, He, Hl. simpl. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_3_4 : seat_select_entail_wit_3_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_select_entail_wit_3_4_split_goal_1.
Qed.

Lemma proof_of_seat_select_entail_wit_4_1_split_goal_1 : seat_select_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hj : j = n) by lia.
  subst j.
  rewrite PreH15 in PreH1.
  destruct (Z_lt_ge_dec t i) as [Htold | Htlast].
  - rewrite app_Znth1 by lia.
    apply PreH16. lia.
  - assert (Ht : t = i) by lia.
    subst t.
    rewrite app_Znth2 by lia.
    rewrite PreH12.
    replace (i - i) with 0 by lia.
    left. split; [exact PreH1 | reflexivity].
Qed.

Lemma proof_of_seat_select_entail_wit_4_1_split_goal_2 : seat_select_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_4_1 : seat_select_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_select_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_seat_select_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_seat_select_entail_wit_4_2_split_goal_1 : seat_select_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hj : j = n) by lia.
  subst j.
  rewrite PreH15 in PreH1.
  destruct (Z_lt_ge_dec t i) as [Htold | Htlast].
  - rewrite app_Znth1 by lia.
    apply PreH16. lia.
  - assert (Ht : t = i) by lia.
    subst t.
    rewrite app_Znth2 by lia.
    rewrite PreH12.
    replace (i - i) with 0 by lia.
    right. split; [lia | reflexivity].
Qed.

Lemma proof_of_seat_select_entail_wit_4_2_split_goal_2 : seat_select_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_seat_select_entail_wit_4_2 : seat_select_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_select_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_seat_select_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_seat_select_return_wit_1 : seat_select_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hi : i = n) by lia.
  rewrite Hi in *.
  prop_apply_p (IntArray.full_Zlength score n scores).
  Intros_p Hscores.
  Exists flags.
  split_pure_spatial.
  - rewrite (IntArray.undef_seg_empty selected n).
    sep_apply_l_atomic (IntArray.seg_to_full selected 0 n flags).
    replace (selected + 0 * sizeof(INT)) with selected by ring.
    replace (n - 0) with n by ring.
    cancel (IntArray.full score n scores).
    cancel (IntArray.full selected n flags).
  - dump_pre_spatial.
    eapply seat_rank_threshold_best__select_result with (n := n).
    + exact Hscores.
    + lia.
    + lia.
    + exact PreH10.
Qed.

Lemma proof_of_seat_solve_return_wit_1_split_goal_1 : seat_solve_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- Znth ?i _ _ = _ => exact (proj1 (proj1 (PreH6 i ltac:(lia))))
  end.
Qed.

Lemma proof_of_seat_solve_return_wit_1_split_goal_2 : seat_solve_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  match goal with
  | |- Znth ?i _ _ = _ => exact (proj1 (proj1 (PreH5 i ltac:(lia))))
  end.
Qed.

Lemma proof_of_seat_solve_return_wit_1_split_goal_3 : seat_solve_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  apply (seat_bestcuts_seatspec__solve_result m n k l
    d ps rs cs flags flags_2).
  - exact PreH3.
  - exact PreH4.
  - intros i Hi. exact (proj1 (proj1 (PreH5 i ltac:(lia)))).
  - intros i Hi. exact (proj1 (proj1 (PreH6 i ltac:(lia)))).
  - intros t Ht.
    destruct PreH17 as [_ Hvalid].
    specialize (Hvalid t Ht).
    destruct Hvalid as [Hx [Hy [Hp [Hq Hadj]]]].
    rewrite PreH3, PreH4.
    split; intros Hrows.
    + destruct Hadj as [[Heq [Ha | Ha]] | [Heq [Ha | Ha]]];
        destruct (Z.min_spec (Znth (4*t+1) ps 0) (Znth (4*t+3) ps 0))
          as [[Hle Hmin] | [Hle Hmin]]; rewrite Hmin; lia.
    + destruct Hadj as [[Heq [Ha | Ha]] | [Heq [Ha | Ha]]];
        destruct (Z.min_spec (Znth (4*t) ps 0) (Znth (4*t+2) ps 0))
          as [[Hle Hmin] | [Hle Hmin]]; rewrite Hmin; lia.
  - exact PreH2.
  - exact PreH1.
Qed.

Lemma proof_of_seat_solve_return_wit_1 : seat_solve_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_seat_solve_return_wit_1_split_goal_1.
  - Goal_apply proof_of_seat_solve_return_wit_1_split_goal_2.
  - Goal_apply proof_of_seat_solve_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_seat_solve_partial_solve_wit_2_pure_split_goal_1 : seat_solve_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros t Ht.
  specialize (PreH13 t Ht).
  lia.
Qed.

Lemma proof_of_seat_solve_partial_solve_wit_2_pure : seat_solve_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_solve_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_seat_solve_partial_solve_wit_3_pure_split_goal_1 : seat_solve_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros t Ht.
  specialize (PreH15 t Ht).
  lia.
Qed.

Lemma proof_of_seat_solve_partial_solve_wit_3_pure : seat_solve_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_seat_solve_partial_solve_wit_3_pure_split_goal_1.
Qed.
