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
From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Import spiral_revision_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2239 Require Import spiral_revision_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2239.spiral_revision_lib.
Local Open Scope sac.

Lemma proof_of_spiral_entail_wit_1 : spiral_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  destruct (spiral_matrix_exists__matrix_foundation n PreH1) as [g Hg].
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try exact Hg.
    intros h Hh. simpl.
    apply spiral_matrix_value_rank__matrix_foundation; auto; lia.
Qed.

Lemma proof_of_spiral_entail_wit_2_split_goal_1 : spiral_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(nia).
  match goal with
  | |- SpiralValue ?h _ _ = _ => rewrite (PreH17 h) by assumption
  end.
  rewrite spiral_rank_shrink__loop_preservation. ring.
Qed.

Lemma proof_of_spiral_entail_wit_2_split_goal_2 : spiral_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_spiral_entail_wit_2_split_goal_3 : spiral_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_spiral_entail_wit_2 : spiral_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_spiral_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_spiral_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_spiral_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_spiral_return_wit_1 : spiral_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hcol : col = 1) by lia.
  assert (Hrank : SpiralRank side row col = 4 * side - row - 2).
  { unfold SpiralRank.
    assert (Hmin : Z.min (Z.min (row - 1) (col - 1))
                          (Z.min (side - row) (side - col)) = 0).
    { rewrite Hcol. replace (1 - 1) with 0 by lia.
      rewrite (Z.min_r (row - 1) 0) by lia.
      apply Z.min_l. apply Z.min_glb; lia. }
    rewrite Hmin. cbn zeta.
    replace (side - 2 * 0) with side by lia.
    replace (row - 0) with row by lia.
    replace (col - 0) with col by lia.
    rewrite (proj2 (Z.eqb_neq row 1) PreH3).
    rewrite (proj2 (Z.eqb_neq col side) PreH2).
    rewrite (proj2 (Z.eqb_neq row side) PreH1). ring. }
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH17.
    + pose proof (PreH18 g PreH17). rewrite Hrank in H. lia.
    + intros h Hh. pose proof (PreH18 h Hh). rewrite Hrank in H. lia.
Qed.

Lemma proof_of_spiral_return_wit_2 : spiral_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrank : SpiralRank side row col = 3 * side - col - 1).
  { unfold SpiralRank.
    assert (Hmin : Z.min (Z.min (row - 1) (col - 1))
                          (Z.min (side - row) (side - col)) = 0).
    { replace (side - row) with 0 by lia.
      rewrite (Z.min_l 0 (side - col)) by lia.
      apply Z.min_r. apply Z.min_glb; lia. }
    rewrite Hmin. cbn zeta.
    replace (side - 2 * 0) with side by lia.
    replace (row - 0) with row by lia.
    replace (col - 0) with col by lia.
    rewrite (proj2 (Z.eqb_neq row 1) PreH3).
    rewrite (proj2 (Z.eqb_neq col side) PreH2).
    assert (Heq : Z.eqb row side = true) by (apply Z.eqb_eq; assumption).
    rewrite Heq. ring. }
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH18.
    + pose proof (PreH19 g PreH18). rewrite Hrank in H. lia.
    + intros h Hh. pose proof (PreH19 h Hh). rewrite Hrank in H. lia.
Qed.

Lemma proof_of_spiral_return_wit_3 : spiral_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hrank : SpiralRank side row col = 3 * side - col - 1).
  { unfold SpiralRank.
    assert (Hmin : Z.min (Z.min (row - 1) (col - 1))
                          (Z.min (side - row) (side - col)) = 0).
    { replace (side - row) with 0 by lia.
      rewrite (Z.min_l 0 (side - col)) by lia.
      apply Z.min_r. apply Z.min_glb; lia. }
    rewrite Hmin. cbn zeta.
    replace (side - 2 * 0) with side by lia.
    replace (row - 0) with row by lia.
    replace (col - 0) with col by lia.
    rewrite (proj2 (Z.eqb_neq row 1) PreH3).
    rewrite (proj2 (Z.eqb_neq col side) PreH2).
    assert (Heq : Z.eqb row side = true) by (apply Z.eqb_eq; assumption).
    rewrite Heq. ring. }
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH17.
    + pose proof (PreH18 g PreH17). rewrite Hrank in H. lia.
    + intros h Hh. pose proof (PreH18 h Hh). rewrite Hrank in H. lia.
Qed.

Lemma proof_of_spiral_return_wit_4 : spiral_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (rank_right__top_right_returns side row col ltac:(lia) ltac:(lia) PreH1 PreH2) as Hrank.
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH17.
    + rewrite (PreH18 g PreH17), Hrank. lia.
    + intros h Hh. rewrite (PreH18 h Hh), Hrank. lia.
Qed.

Lemma proof_of_spiral_return_wit_5 : spiral_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (rank_right__top_right_returns side row col ltac:(lia) ltac:(lia) PreH1 PreH2) as Hrank.
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH18.
    + rewrite (PreH19 g PreH18), Hrank. lia.
    + intros h Hh. rewrite (PreH19 h Hh), Hrank. lia.
Qed.

Lemma proof_of_spiral_return_wit_6 : spiral_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (rank_top__top_right_returns side row col ltac:(lia) ltac:(lia) PreH1) as Hrank.
  Exists g.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + exact PreH14.
    + rewrite (PreH15 g PreH14), Hrank. lia.
    + intros h Hh. rewrite (PreH15 h Hh), Hrank. lia.
Qed.
