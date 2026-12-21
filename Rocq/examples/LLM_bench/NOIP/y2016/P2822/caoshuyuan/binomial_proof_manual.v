From SimpleC.Verification Require Import VCPrelude.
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
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Import binomial_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan Require Import binomial_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.caoshuyuan.binomial_lib.
Local Open Scope sac.

Lemma proof_of_combination_table_safety_wit_17_split_goal_1 : combination_table_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 j ltac:(lia)) as Hcur.
  pose proof (PreH12 (j - 1) ltac:(lia)) as Hprev.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_combination_table_safety_wit_17_split_goal_2 : combination_table_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 j ltac:(lia)) as Hcur.
  pose proof (PreH12 (j - 1) ltac:(lia)) as Hprev.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_combination_table_safety_wit_17 : combination_table_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_combination_table_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_combination_table_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_combination_table_safety_wit_26_split_goal_1 : combination_table_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH22) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_26_split_goal_2 : combination_table_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH22) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_26 : combination_table_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_combination_table_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_combination_table_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_combination_table_safety_wit_29_split_goal_1 : combination_table_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH22) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_29_split_goal_2 : combination_table_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH22) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_29 : combination_table_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_combination_table_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_combination_table_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_combination_table_safety_wit_37_split_goal_1 : combination_table_safety_wit_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH24) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_37_split_goal_2 : combination_table_safety_wit_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_ent : forall rows x lo hi m,
    indexed_seg (IntArray2.row_at x m) lo hi rows |--
    “ Forall (fun row_values => Zlength row_values = m) rows ”).
  { induction rows as [|row_values rows IH]; intros x lo hi m; simpl indexed_seg.
    - Intros. dump_pre_spatial. constructor.
    - unfold IntArray2.row_at at 1.
      prop_apply (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x m lo) m row_values).
      Intros_p Hrow.
      prop_apply (IH x (lo+1) hi m). Intros_p Hrows.
      dump_pre_spatial. constructor; assumption. }
  prop_apply (IntArray2.full_Zlength prefix width width ps). Intros_p Hlen.
  unfold IntArray2.full, indexed_full.
  prop_apply (Hshape_ent ps prefix 0 width width). Intros_p Hshape.
  pose proof (binomial_native_completed_bounds__matrix_safety
    width ps (i*width+j) Hshape Hlen PreH24) as Hnative.
  pose proof (Hnative (i-1) j inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hup.
  pose proof (Hnative i (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hleft.
  pose proof (Hnative (i-1) (j-1) inhabitant ltac:(lia) ltac:(lia) ltac:(lia)) as Hdiag.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_combination_table_safety_wit_37 : combination_table_safety_wit_37.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_combination_table_safety_wit_37_split_goal_1.
  - Goal_apply proof_of_combination_table_safety_wit_37_split_goal_2.
Qed.

Lemma proof_of_combination_table_entail_wit_1 : combination_table_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  replace (2000 + 1) with 2001 in * by lia.
  Exists (@nil Z) initial_table 2001 0.
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    split_pure_spatial.
    + sep_apply_l_atomic (IntArray.undef_full_to_undef_seg row 2001).
      sepcon_assoc_change. cancel.
    + dump_pre_spatial. reflexivity.
  - split_pures; dump_pre_spatial; try lia.
Qed.

Lemma proof_of_combination_table_entail_wit_3 : combination_table_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hj : j = 2001) by lia.
  subst j width.
  replace (2000 + 1) with 2001 in * by lia.
  prop_apply_p (IntArray.full_Zlength row 2001 (replace_Znth 0 1 rs)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  pose proof (binomial_initial_row__initialization k 2000 rs
    ltac:(lia) PreH2 Hlen (fun c Hc => proj1 (PreH7 c Hc))) as [Hrow Hrange].
  assert (Hfirst : IntArray2.full prefix 2001 2001 ps |--
    “ Zlength (Znth 0 ps nil) = 2001 ”).
  { sep_apply_l_atomic (IntArray2.full_split_to_missing_i prefix 0 2001 2001 ps ltac:(lia)).
    prop_apply_p (IntArray2.ElemArray.full_Zlength
      (IntArray2.row_addr prefix 2001 0) 2001 (Znth 0 ps nil)).
    Intros_p Hhead. dump_pre_spatial. exact Hhead. }
  prop_apply_p Hfirst. Intros_p Hhead.
  assert (Hzero : forall c, 0 <= c < 2001 -> Znth c (concat ps) 0 = 0).
  { intros c Hc.
    rewrite (binomial_first_row_concat__matrix_initialization ps 2001 c ltac:(lia) Hhead Hc).
    exact (proj2 (PreH7 c Hc)). }
  assert (Hprefix : BinomialPrefix k 2001 2001 (concat ps)).
  { apply binomial_initial_prefix__initialization; try lia; exact Hzero. }
  assert (Hbounds : forall p, 0 <= p < 2001 ->
    0 <= Znth p (concat ps) 0 <= 4004001).
  { intros p Hp. rewrite Hzero by exact Hp. lia. }
  Exists (replace_Znth 0 1 rs) ps 2001 2001 1.
  replace (1 * 2001) with 2001 by ring.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_combination_table_entail_wit_5 : combination_table_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_Zlength row width
    (replace_Znth j
      (Z.rem (Znth j rs 0 + Znth (j - 1) rs 0) k) rs)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  pose proof (rolling_residues_replace_step__rolling_pascal
    k i width j rs ltac:(lia) PreH5 ltac:(lia)
    Hlen PreH11 PreH12) as [Hroll Hrange].
  Exists (replace_Znth j
    (Z.rem (Znth j rs 0 + Znth (j - 1) rs 0) k) rs) ps width i (j - 1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_combination_table_entail_wit_6 : combination_table_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hj : j=0) by lia. subst j.
  assert (Hshape_rec : forall rows x lo hi w,
    indexed_seg (IntArray2.row_at x w) lo hi rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { induction rows as [|r rows IH]; intros x lo hi w.
    - simpl indexed_seg. Intros. dump_pre_spatial. constructor.
    - simpl indexed_seg. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x w lo) w r).
      Intros_p Hr. prop_apply_p (IH x (lo+1) hi w). Intros_p Hrs.
      dump_pre_spatial. constructor; assumption. }
  assert (Hfullshape : forall x n w rows,
    IntArray2.full x n w rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { intros. unfold IntArray2.full, indexed_full. apply Hshape_rec. }
  set (psn := replace_Znth i
    (replace_Znth 0 0 (Znth i ps inhabitant)) ps).
  prop_apply_p (IntArray2.full_Zlength prefix width width psn).
  Intros_p Hlen.
  prop_apply_p (Hfullshape prefix width width psn).
  Intros_p Hshapen.
  unfold psn in Hlen, Hshapen. rewrite Zlength_replace_Znth in Hlen.
  assert (Hshape : Forall (fun row : list Z => Zlength row=width) ps).
  { eapply binomial_update_shape_undo__native_prefix_transition; eauto; lia. }
  assert (Hconcat : concat psn = replace_Znth (i*width+0) 0 (concat ps)).
  { unfold psn. apply binomial_concat_nested_update__native_prefix_transition; try assumption; lia. }
  assert (Hflatlen : Zlength (concat ps)=width*width).
  { rewrite (binomial_concat_length__table_result ps width Hshape), Hlen. reflexivity. }
  destruct (binomial_prefix_replace_step__native_prefix_transition k width i 0
    (concat ps) 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hflatlen; nia)
    ltac:(rewrite Z.add_0_r; exact PreH13) ltac:(rewrite Z.add_0_r; exact PreH14) ltac:(symmetry; apply binomial_count_first_column_zero__loop_boundaries; lia)
    ltac:(lia)) as [Hprefix Hbounds].
  rewrite <- Hconcat in Hprefix, Hbounds.
  replace (i*width+0+1) with (i*width+1) in Hprefix, Hbounds by ring.
  Exists rs psn width i 1.
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption|lia].
Qed.

Lemma proof_of_combination_table_entail_wit_7_1 : combination_table_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_rec : forall rows x lo hi w,
    indexed_seg (IntArray2.row_at x w) lo hi rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { induction rows as [|r rows IH]; intros x lo hi w.
    - simpl indexed_seg. Intros. dump_pre_spatial. constructor.
    - simpl indexed_seg. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x w lo) w r).
      Intros_p Hr. prop_apply_p (IH x (lo+1) hi w). Intros_p Hrs.
      dump_pre_spatial. constructor; assumption. }
  assert (Hfullshape : forall x n w rows,
    IntArray2.full x n w rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { intros. unfold IntArray2.full, indexed_full. apply Hshape_rec. }
  set (v := Znth j (Znth (i-1) ps inhabitant) 0 +
    Znth (j-1) (Znth i ps inhabitant) 0 -
    Znth (j-1) (Znth (i-1) ps inhabitant) 0 + 1).
  set (psn := replace_Znth i
    (replace_Znth j v (Znth i ps inhabitant)) ps).
  prop_apply_p (IntArray2.full_Zlength prefix width width psn).
  Intros_p Hlen.
  prop_apply_p (Hfullshape prefix width width psn).
  Intros_p Hshapen.
  unfold psn in Hlen, Hshapen. rewrite Zlength_replace_Znth in Hlen.
  assert (Hshape : Forall (fun row : list Z => Zlength row=width) ps).
  { eapply binomial_update_shape_undo__native_prefix_transition; eauto; lia. }
  assert (Hconcat : concat psn = replace_Znth (i*width+j) v (concat ps)).
  { unfold psn. apply binomial_concat_nested_update__native_prefix_transition; try assumption; lia. }
  assert (Hflatlen : Zlength (concat ps)=width*width).
  { rewrite (binomial_concat_length__table_result ps width Hshape), Hlen. reflexivity. }
  assert (Hbit : (if Sum.prop_dec
    (j<=i /\ (k | LucasBinomialCoefficient i j)) then 1 else 0)=1).
  { destruct (Sum.prop_dec _) as [Hyes|Hno]; [reflexivity|].
    exfalso. apply Hno. split; [exact PreH2|].
    apply (proj1 (rolling_zero_divisibility__prefix_count
      k i width rs j ltac:(lia) ltac:(lia) PreH21)). exact PreH1. }
  assert (Hv : v=BinomialDivisibleCount k i j).
  { unfold v.
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) j inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      i (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (i*width+(j-1)) with (i*width+j-1) by ring.
    replace ((i-1)*width+(j-1)) with ((i-1)*width+j-1) by ring.
    pose proof (binomial_prefix_next_value__prefix_count k width i j
      (concat ps) 1 ltac:(lia) ltac:(lia) ltac:(lia) PreH23 Hbit) as Hnext.
    lia. }
  assert (Hvb : 0<=v<=4004001).
  { rewrite Hv. apply binomial_count_bounds__prefix_count; lia. }
  destruct (binomial_prefix_replace_step__native_prefix_transition k width i j
    (concat ps) v ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hflatlen; nia)
    PreH23 PreH24 Hv Hvb) as [Hprefix Hbounds].
  rewrite <- Hconcat in Hprefix, Hbounds.
  replace (i*width+j+1) with (i*width+(j+1)) in Hprefix, Hbounds by ring.
  Exists rs psn width i (j+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption|lia].
Qed.

Lemma proof_of_combination_table_entail_wit_7_2 : combination_table_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_rec : forall rows x lo hi w,
    indexed_seg (IntArray2.row_at x w) lo hi rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { induction rows as [|r rows IH]; intros x lo hi w.
    - simpl indexed_seg. Intros. dump_pre_spatial. constructor.
    - simpl indexed_seg. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x w lo) w r).
      Intros_p Hr. prop_apply_p (IH x (lo+1) hi w). Intros_p Hrs.
      dump_pre_spatial. constructor; assumption. }
  assert (Hfullshape : forall x n w rows,
    IntArray2.full x n w rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { intros. unfold IntArray2.full, indexed_full. apply Hshape_rec. }
  set (v := Znth j (Znth (i-1) ps inhabitant) 0 +
    Znth (j-1) (Znth i ps inhabitant) 0 -
    Znth (j-1) (Znth (i-1) ps inhabitant) 0 ).
  set (psn := replace_Znth i
    (replace_Znth j v (Znth i ps inhabitant)) ps).
  prop_apply_p (IntArray2.full_Zlength prefix width width psn).
  Intros_p Hlen.
  prop_apply_p (Hfullshape prefix width width psn).
  Intros_p Hshapen.
  unfold psn in Hlen, Hshapen. rewrite Zlength_replace_Znth in Hlen.
  assert (Hshape : Forall (fun row : list Z => Zlength row=width) ps).
  { eapply binomial_update_shape_undo__native_prefix_transition; eauto; lia. }
  assert (Hconcat : concat psn = replace_Znth (i*width+j) v (concat ps)).
  { unfold psn. apply binomial_concat_nested_update__native_prefix_transition; try assumption; lia. }
  assert (Hflatlen : Zlength (concat ps)=width*width).
  { rewrite (binomial_concat_length__table_result ps width Hshape), Hlen. reflexivity. }
  assert (Hbit : (if Sum.prop_dec
    (j<=i /\ (k | LucasBinomialCoefficient i j)) then 1 else 0)=0).
  { destruct (Sum.prop_dec _) as [Hyes|Hno]; [destruct Hyes; lia|reflexivity]. }
  assert (Hv : v=BinomialDivisibleCount k i j).
  { unfold v.
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) j inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      i (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (i*width+(j-1)) with (i*width+j-1) by ring.
    replace ((i-1)*width+(j-1)) with ((i-1)*width+j-1) by ring.
    pose proof (binomial_prefix_next_value__prefix_count k width i j
      (concat ps) 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH22 Hbit) as Hnext.
    lia. }
  assert (Hvb : 0<=v<=4004001).
  { rewrite Hv. apply binomial_count_bounds__prefix_count; lia. }
  destruct (binomial_prefix_replace_step__native_prefix_transition k width i j
    (concat ps) v ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hflatlen; nia)
    PreH22 PreH23 Hv Hvb) as [Hprefix Hbounds].
  rewrite <- Hconcat in Hprefix, Hbounds.
  replace (i*width+j+1) with (i*width+(j+1)) in Hprefix, Hbounds by ring.
  Exists rs psn width i (j+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption|lia].
Qed.

Lemma proof_of_combination_table_entail_wit_7_3 : combination_table_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape_rec : forall rows x lo hi w,
    indexed_seg (IntArray2.row_at x w) lo hi rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { induction rows as [|r rows IH]; intros x lo hi w.
    - simpl indexed_seg. Intros. dump_pre_spatial. constructor.
    - simpl indexed_seg. unfold IntArray2.row_at at 1.
      prop_apply_p (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr x w lo) w r).
      Intros_p Hr. prop_apply_p (IH x (lo+1) hi w). Intros_p Hrs.
      dump_pre_spatial. constructor; assumption. }
  assert (Hfullshape : forall x n w rows,
    IntArray2.full x n w rows |--
      “ Forall (fun row : list Z => Zlength row=w) rows ”).
  { intros. unfold IntArray2.full, indexed_full. apply Hshape_rec. }
  set (v := Znth j (Znth (i-1) ps inhabitant) 0 +
    Znth (j-1) (Znth i ps inhabitant) 0 -
    Znth (j-1) (Znth (i-1) ps inhabitant) 0 ).
  set (psn := replace_Znth i
    (replace_Znth j v (Znth i ps inhabitant)) ps).
  prop_apply_p (IntArray2.full_Zlength prefix width width psn).
  Intros_p Hlen.
  prop_apply_p (Hfullshape prefix width width psn).
  Intros_p Hshapen.
  unfold psn in Hlen, Hshapen. rewrite Zlength_replace_Znth in Hlen.
  assert (Hshape : Forall (fun row : list Z => Zlength row=width) ps).
  { eapply binomial_update_shape_undo__native_prefix_transition; eauto; lia. }
  assert (Hconcat : concat psn = replace_Znth (i*width+j) v (concat ps)).
  { unfold psn. apply binomial_concat_nested_update__native_prefix_transition; try assumption; lia. }
  assert (Hflatlen : Zlength (concat ps)=width*width).
  { rewrite (binomial_concat_length__table_result ps width Hshape), Hlen. reflexivity. }
  assert (Hbit : (if Sum.prop_dec
    (j<=i /\ (k | LucasBinomialCoefficient i j)) then 1 else 0)=0).
  { destruct (Sum.prop_dec _) as [Hyes|Hno]; [|reflexivity].
    exfalso. apply PreH1.
    apply (proj2 (rolling_zero_divisibility__prefix_count
      k i width rs j ltac:(lia) ltac:(lia) PreH21)). exact (proj2 Hyes). }
  assert (Hv : v=BinomialDivisibleCount k i j).
  { unfold v.
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) j inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      i (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite (binomial_concat_observe__native_prefix_transition ps width
      (i-1) (j-1) inhabitant Hshape ltac:(lia) ltac:(lia) ltac:(lia)).
    replace (i*width+(j-1)) with (i*width+j-1) by ring.
    replace ((i-1)*width+(j-1)) with ((i-1)*width+j-1) by ring.
    pose proof (binomial_prefix_next_value__prefix_count k width i j
      (concat ps) 0 ltac:(lia) ltac:(lia) ltac:(lia) PreH23 Hbit) as Hnext.
    lia. }
  assert (Hvb : 0<=v<=4004001).
  { rewrite Hv. apply binomial_count_bounds__prefix_count; lia. }
  destruct (binomial_prefix_replace_step__native_prefix_transition k width i j
    (concat ps) v ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite Hflatlen; nia)
    PreH23 PreH24 Hv Hvb) as [Hprefix Hbounds].
  rewrite <- Hconcat in Hprefix, Hbounds.
  replace (i*width+j+1) with (i*width+(j+1)) in Hprefix, Hbounds by ring.
  Exists rs psn width i (j+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption|lia].
Qed.

Lemma proof_of_combination_table_entail_wit_8 : combination_table_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hj : j = width) by lia. subst j.
  replace (i * width + width) with ((i + 1) * width) in * by ring.
  pose proof (rolling_residues_degree_advance__loop_boundaries
    k i width 2000 rs PreH5 PreH4 ltac:(lia) PreH19) as Hrow.
  Exists rs ps width width (i + 1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_combination_table_return_wit_1 : combination_table_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hshape : forall rows m p lo hi,
    indexed_seg (IntArray2.row_at p m) lo hi rows |--
    “ Forall (fun row_values : list Z => Zlength row_values = m) rows ”).
  {
    intros rows m p lo hi. revert lo.
    induction rows as [|row_values rows IH]; intros lo; simpl indexed_seg.
    - LLM_pre_process ltac:(lia).
    - prop_apply_p (IH (lo+1)). Intros_p Htail.
      unfold IntArray2.row_at.
      prop_apply_p (IntArray2.ElemArray.full_Zlength
        (IntArray2.row_addr p m lo) m row_values).
      Intros_p Hhead. dump_pre_spatial. constructor; assumption.
  }
  assert (Hi : i=width) by lia. subst i.
  prop_apply_p (IntArray2.full_Zlength prefix width width ps).
  Intros_p Hps.
  pose proof (Hshape ps width prefix 0 width) as HshapeFull.
  change (IntArray2.full prefix width width ps |--
    “ Forall (fun row : list Z => Zlength row = width) ps ”) in HshapeFull.
  prop_apply_p HshapeFull.
  Intros_p Hrows.
  assert (Hobs : forall r c, 0 <= r < 2001 -> 0 <= c < 2001 ->
    Znth c (Znth r ps nil) 0 = Znth (r*2001+c) (concat ps) 0).
  { intros r c Hr Hc. replace 2001 with width by lia.
    apply binomial_concat_observation__matrix_final_result;
      try assumption; lia. }
  assert (Hsem : BinomialTable k 2000 ps /\
    (forall r c, 0 <= r <= 2000 -> 0 <= c <= 2000 ->
      0 <= Znth c (Znth r ps nil) 0 <= 4004001)).
  {
    apply (binomial_prefix_to_table__table_result k 2000 (concat ps) ps);
      try lia; try exact Hobs.
    - replace (2000+1) with width by lia. exact PreH12.
    - replace (2000+1) with width by lia. exact PreH13.
  }
  Exists rs ps. replace (2000+1) with width by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact (proj1 Hsem).
    + dump_pre_spatial. intros a b Hab. apply (proj2 Hsem); lia.
Qed.

Lemma proof_of_combination_query_return_wit_1_split_goal_1 : combination_query_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (binomial_table_outer_length__query_semantic_length k table
    ltac:(lia) PreH7) as Hlength.
  rewrite (Znth_indep table n inhabitant nil) by lia.
  apply PreH7; lia.
Qed.

Lemma proof_of_combination_query_return_wit_1 : combination_query_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_combination_query_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_combination_table_entail_wit_2 : combination_table_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (psn := replace_Znth 0 (replace_Znth j 0 (Znth 0 ps inhabitant)) ps).
  prop_apply_p (IntArray.seg_Zlength row 0 (j+1) (rs ++ [0])).
  Intros_p Hrslen.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hrslen.
  prop_apply_p (IntArray2.full_Zlength prefix width width psn).
  Intros_p Hpslen.
  unfold psn in Hpslen. rewrite Zlength_replace_Znth in Hpslen.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i prefix 0 width width psn ltac:(lia)).
  prop_apply_p (IntArray2.ElemArray.full_Zlength
    (IntArray2.row_addr prefix width 0) width (Znth 0 psn nil)).
  Intros_p Hhead.
  sep_apply_l_atomic (IntArray2.missing_i_merge_to_full prefix 0 width width psn
    (Znth 0 psn nil) ltac:(lia)).
  rewrite replace_Znth_Znth.
  unfold psn in Hhead.
  rewrite Znth_replace_Znth_Same in Hhead by lia.
  rewrite Zlength_replace_Znth in Hhead.
  assert (Hdefault : Znth 0 ps inhabitant = Znth 0 ps nil).
  { apply Znth_indep. lia. }
  assert (Hzero : forall c, 0 <= c < j+1 ->
    Znth c (rs ++ [0]) 0 = 0 /\ Znth c (Znth 0 psn nil) 0 = 0).
  { intros c Hc. split.
    - destruct (Z.eq_dec c j) as [Heq | Hneq].
      + subst c. rewrite app_Znth2 by lia.
        replace (j - Zlength rs) with 0 by lia. reflexivity.
      + rewrite app_Znth1 by lia. exact (proj1 (PreH7 c ltac:(lia))).
    - unfold psn. rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c j) as [Heq | Hneq].
      + subst c. rewrite Znth_replace_Znth_Same by lia. reflexivity.
      + rewrite Znth_replace_Znth_Diff by lia. rewrite Hdefault.
        exact (proj2 (PreH7 c ltac:(lia))). }
  Exists (rs ++ [0]) psn width (j+1).
  split_pure_spatial.
  - sepcon_assoc_change. cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.
