From SimpleC.Verification Require Import VCPrelude.
From compcert.lib Require Import Zbits.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7961.p7961_lib.
Local Open Scope sac.

(* Bounds used by the generated table-access obligations. *)
Lemma seq_shift_nat : forall start n : nat,
  seq (S start) n = map S (seq start n).
Proof.
  intros start n. revert start.
  induction n as [|n IH]; intro start; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma BinomialTablePrefix_cell_bounds : forall (table : list (list Z))
    (row column r c : Z) (inhabitant : list Z),
  Zlength table = 31 ->
  0 <= r < 31 -> 0 <= c <= r ->
  (r < row \/ (r = row /\ c < column)) ->
  BinomialTablePrefix table row column ->
  0 <= Znth c (Znth r table inhabitant) 0 /\
  Znth c (Znth r table inhabitant) 0 < SequenceModulus.
Proof.
  intros table row column r c inhabitant Hlen Hr Hc Hbefore Hprefix.
  assert (Hpref := Hprefix r c Hr Hc Hbefore).
  unfold TwoIndex in Hpref.
  rewrite (@Znth_indep (list Z) table r [] inhabitant) in Hpref by lia.
  rewrite Hpref.
  pose proof (Z.mod_pos_bound (Binomial (Z.to_nat r) (Z.to_nat c))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hb.
  exact Hb.
Qed.

Lemma ZInterval_empty : forall lower upper : Z,
  upper <= lower -> ZInterval lower upper = [].
Proof.
  intros lower upper H.
  unfold ZInterval.
  assert (Hz : Z.to_nat (upper - lower) = 0%nat).
  { apply Coqlib.Z_to_nat_neg. lia. }
  rewrite Hz. reflexivity.
Qed.

Lemma ZInterval_step : forall lower upper : Z,
  lower < upper ->
  ZInterval lower upper = lower :: ZInterval (lower + 1) upper.
Proof.
  intros lower upper H.
  unfold ZInterval.
  assert (Hznonneg : 0 <= upper - (lower + 1)) by lia.
  assert (Hzs : Z.to_nat (upper - lower) =
                S (Z.to_nat (upper - (lower + 1)))).
  { assert (Heq : upper - lower = Z.succ (upper - (lower + 1))) by lia.
    rewrite Heq. apply Z2Nat.inj_succ; lia. }
  rewrite Hzs.
  simpl.
  f_equal.
  - lia.
  - rewrite seq_shift_nat.
    rewrite map_map.
    apply map_ext.
    intro offset.
    rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma pow_mod_id : forall base exponent : Z,
  0 <= exponent ->
  ((base mod SequenceModulus) ^ exponent) mod SequenceModulus =
  base ^ exponent mod SequenceModulus.
Proof.
  intros base exponent Hexp.
  assert (Hnat : forall n : nat,
    ((base mod SequenceModulus) ^ Z.of_nat n) mod SequenceModulus =
    base ^ Z.of_nat n mod SequenceModulus).
  { induction n as [|n IH].
    - vm_compute; reflexivity.
    - rewrite Nat2Z.inj_succ.
      rewrite (Z.pow_succ_r (base mod SequenceModulus) (Z.of_nat n)) by lia.
      rewrite (Z.pow_succ_r base (Z.of_nat n)) by lia.
      replace ((base mod SequenceModulus) *
        (base mod SequenceModulus) ^ Z.of_nat n) with
        ((base mod SequenceModulus) ^ Z.of_nat n *
         (base mod SequenceModulus)) by ring.
      replace (base * base ^ Z.of_nat n) with
        (base ^ Z.of_nat n * base) by ring.
      transitivity
        ((((base mod SequenceModulus) ^ Z.of_nat n mod SequenceModulus) *
          ((base mod SequenceModulus) mod SequenceModulus)) mod SequenceModulus).
      + apply Z.mul_mod; unfold SequenceModulus; lia.
      + transitivity
          ((((base ^ Z.of_nat n) mod SequenceModulus) *
            (base mod SequenceModulus)) mod SequenceModulus).
        * rewrite IH.
          rewrite (Z.mod_mod base SequenceModulus) by (unfold SequenceModulus; lia).
          reflexivity.
        * symmetry.
          apply Z.mul_mod; unfold SequenceModulus; lia. }
  replace exponent with (Z.of_nat (Z.to_nat exponent)) by
    (apply Z2Nat.id; exact Hexp).
  apply Hnat.
Qed.

Lemma WeightPowerTablePrefix_cell_bounds : forall (table : list (list Z))
    (weights : list Z) (count row column r c : Z) (inhabitant : list Z),
  Zlength table = 101 ->
  0 <= r < 101 -> 0 <= c <= count ->
  (r < row \/ (r = row /\ c < column)) ->
  WeightPowerTablePrefix table weights count row column ->
  0 <= Znth c (Znth r table inhabitant) 0 /\
  Znth c (Znth r table inhabitant) 0 < SequenceModulus.
Proof.
  intros table weights count row column r c inhabitant Hlen Hr Hc Hbefore Hprefix.
  assert (Hpref := Hprefix r c Hr Hc Hbefore).
  unfold TwoIndex in Hpref.
  rewrite (@Znth_indep (list Z) table r [] inhabitant) in Hpref by lia.
  rewrite Hpref.
  pose proof (Z.mod_pos_bound (Znth r weights 0 ^ c)
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hb.
  exact Hb.
Qed.

Lemma EvaluationTableProgress_cell_bounds : forall
    (table : list (list (list Z))) (count last_exponent point : Z)
    (weights : list Z) (exponent used carry e u c : Z)
    (inhabitant_planes : list (list Z)) (inhabitant_rows : list Z),
  Zlength table = 102 ->
  Zlength (Znth e table (@nil (list Z))) = 31 ->
  0 <= e < 102 -> 0 <= u < 31 ->
  0 <= e <= last_exponent + 1 -> 0 <= u <= count -> 0 <= c <= u / 2 ->
  (exponent < e \/ (e = exponent /\ (u < used \/ (u = used /\ c < carry)))) ->
  EvaluationTableProgress table count last_exponent point weights exponent used carry ->
  0 <= Znth c (Znth u (Znth e table inhabitant_planes) inhabitant_rows) 0 /\
  Znth c (Znth u (Znth e table inhabitant_planes) inhabitant_rows) 0 < SequenceModulus.
Proof.
  intros table count last_exponent point weights exponent used carry e u c
    inhabitant_planes inhabitant_rows Htable Hplane HeRange HuRange He Hu Hc
    Hbefore Hprogress.
  assert (Hpref := Hprogress e u c He Hu Hc Hbefore).
  unfold ThreeIndex, TwoIndex in Hpref.
  rewrite (@Znth_indep (list Z) (Znth e table (@nil (list Z))) u (@nil Z) inhabitant_rows) in Hpref by lia.
  rewrite (@Znth_indep (list (list Z)) table e (@nil (list Z)) inhabitant_planes) in Hpref by lia.
  rewrite Hpref. unfold SequenceEvaluation.
  pose proof (Z.mod_pos_bound
    (fold_right Z.add 0 (map (fun indices =>
      SequenceWeight weights indices *
      point ^ BinaryWeight (c + ExponentSumFrom e indices))
      (ExponentSequences (Z.to_nat (count - u)) (ZInterval e (last_exponent + 1)))))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hb.
  exact Hb.
Qed.

Lemma ZInterval_Zlength : forall lower upper : Z,
  lower <= upper -> Zlength (ZInterval lower upper) = upper - lower.
Proof.
  assert (Hmain : forall n : nat, forall lower upper : Z,
    n = Z.to_nat (upper - lower) ->
    lower <= upper ->
    Zlength (ZInterval lower upper) = upper - lower).
  { induction n as [|n IH]; intros lower upper Hn Hle.
    - destruct (Z_lt_le_dec lower upper) as [Hlt | Hge].
      + assert (Hzs : Z.to_nat (upper - lower) =
                      S (Z.to_nat (upper - (lower + 1)))).
        { assert (Heq : upper - lower = Z.succ (upper - (lower + 1))) by lia.
          rewrite Heq. apply Z2Nat.inj_succ; lia. }
        rewrite Hzs in Hn. inversion Hn.
      + assert (Heq : upper = lower) by lia. subst upper.
        rewrite ZInterval_empty by lia.
        rewrite Zlength_nil. lia.
    - destruct (Z_lt_le_dec lower upper) as [Hlt | Hge].
      + assert (Hzs : Z.to_nat (upper - lower) =
                      S (Z.to_nat (upper - (lower + 1)))).
        { assert (Heq : upper - lower = Z.succ (upper - (lower + 1))) by lia.
          rewrite Heq. apply Z2Nat.inj_succ; lia. }
        rewrite Hzs in Hn. injection Hn as HtailN.
        rewrite ZInterval_step by lia.
        rewrite Zlength_cons.
        assert (Htail := IH (lower + 1) upper HtailN ltac:(lia)).
        rewrite Htail. lia.
      + assert (Hz : Z.to_nat (upper - lower) = 0%nat).
        { apply Coqlib.Z_to_nat_neg. lia. }
        rewrite Hz in Hn. inversion Hn. }
  intros lower upper Hle.
  apply Hmain with (n := Z.to_nat (upper - lower)).
  - reflexivity.
  - exact Hle.
Qed.

Lemma ZInterval_Znth : forall lower upper index : Z,
  0 <= index < upper - lower ->
  Znth index (ZInterval lower upper) 0 = lower + index.
Proof.
  assert (Hmain : forall n : nat, forall lower upper index : Z,
    n = Z.to_nat index ->
    0 <= index < upper - lower ->
    Znth index (ZInterval lower upper) 0 = lower + index).
  { induction n as [|n IH]; intros lower upper index Hn Hbounds.
    - assert (Hindex : index = 0).
      { pose proof (Z2Nat.id index ltac:(lia)) as Hz.
        rewrite <- Hn in Hz. simpl in Hz. lia. }
      subst index.
      rewrite ZInterval_step by lia.
      rewrite Znth0_cons. lia.
    - destruct (Z_lt_le_dec 0 index) as [Hpos | Hnonpos].
      + assert (Hzs : Z.to_nat index = S (Z.to_nat (index - 1))).
        { assert (Heq : Z.to_nat index = Z.to_nat (Z.succ (index - 1))) by
            (f_equal; lia).
          rewrite Heq. apply Z2Nat.inj_succ; lia. }
        rewrite Hzs in Hn. injection Hn as HtailN.
        rewrite ZInterval_step by lia.
        rewrite (@Znth_cons Z 0 index lower (ZInterval (lower + 1) upper)) by lia.
        assert (Htail := IH (lower + 1) upper (index - 1) HtailN ltac:(lia)).
        rewrite Htail. lia.
      + assert (Hindex : index = 0) by lia. subst index.
        simpl in Hn. inversion Hn. }
  intros lower upper index Hbounds.
  apply Hmain with (n := Z.to_nat index).
  - reflexivity.
  - exact Hbounds.
Qed.

Lemma EvaluationWeights_Znth : forall (powers : list (list Z)) (last_exponent exponent : Z),
  0 <= exponent <= last_exponent ->
  Znth exponent (EvaluationWeights powers last_exponent) 0 = TwoIndex powers exponent 1.
Proof.
  intros powers last_exponent exponent Hexponent.
  unfold EvaluationWeights.
  assert (Hlength := ZInterval_Zlength 0 (last_exponent + 1) ltac:(lia)).
  rewrite (@Znth_map Z Z (fun exponent => TwoIndex powers exponent 1)
    (ZInterval 0 (last_exponent + 1)) exponent 0 0) by lia.
  rewrite (ZInterval_Znth 0 (last_exponent + 1) exponent) by lia.
  f_equal; lia.
Qed.

Lemma WeightPowerTablePrefix_consistent : forall (powers : list (list Z))
    (values : list Z) (count last_exponent : Z),
  1 <= count -> 0 <= last_exponent ->
  WeightPowerTablePrefix powers values count (last_exponent + 1) 0 ->
  WeightPowerTableConsistent powers last_exponent count.
Proof.
  intros powers values count last_exponent Hcount Hlast Hprefix.
  unfold WeightPowerTableConsistent.
  unfold WeightPowerTablePrefix in Hprefix |- *.
  intros exponent degree Hexp Hdegree Hbefore.
  destruct Hbefore as [Hrow | [Hrow Hcolumn]].
  - assert (HrowLe : exponent <= last_exponent) by lia.
    assert (Hvalue := Hprefix exponent degree Hexp Hdegree ltac:(left; lia)).
    assert (HvalueOne := Hprefix exponent 1 Hexp ltac:(lia) ltac:(left; lia)).
    rewrite Hvalue.
    rewrite (EvaluationWeights_Znth powers last_exponent exponent ltac:(lia)).
    rewrite HvalueOne.
    replace (Znth exponent values 0 ^ 1) with (Znth exponent values 0) by ring.
    symmetry. apply pow_mod_id. lia.
  - lia.
Qed.

Ltac qcp_open_target statement :=
  unfold statement;
  lazymatch goal with
  | |- ?A \/ ?B => left
  | |- ?A -> ?B => intros ?; unfold B
  | |- _ => idtac
  end;
  intros.

Lemma proof_of_modular_product_safety_wit_1 : modular_product_safety_wit_1.
Proof. qcp_open_target modular_product_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_product_safety_wit_2 : modular_product_safety_wit_2.
Proof. qcp_open_target modular_product_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_product_safety_wit_3 : modular_product_safety_wit_3.
Proof. qcp_open_target modular_product_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_sum_safety_wit_1 : modular_sum_safety_wit_1.
Proof. qcp_open_target modular_sum_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_sum_safety_wit_2 : modular_sum_safety_wit_2.
Proof. qcp_open_target modular_sum_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_sum_safety_wit_3 : modular_sum_safety_wit_3.
Proof. qcp_open_target modular_sum_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_modular_sum_safety_wit_4 : modular_sum_safety_wit_4.
Proof. qcp_open_target modular_sum_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_1 : build_binomial_table_safety_wit_1.
Proof. qcp_open_target build_binomial_table_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_2 : build_binomial_table_safety_wit_2.
Proof. qcp_open_target build_binomial_table_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_3 : build_binomial_table_safety_wit_3.
Proof. qcp_open_target build_binomial_table_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_4 : build_binomial_table_safety_wit_4.
Proof. qcp_open_target build_binomial_table_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_5 : build_binomial_table_safety_wit_5.
Proof. qcp_open_target build_binomial_table_safety_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_6 : build_binomial_table_safety_wit_6.
Proof. qcp_open_target build_binomial_table_safety_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_7 : build_binomial_table_safety_wit_7.
Proof. qcp_open_target build_binomial_table_safety_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_8 : build_binomial_table_safety_wit_8.
Proof. qcp_open_target build_binomial_table_safety_wit_8; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_9 : build_binomial_table_safety_wit_9.
Proof. qcp_open_target build_binomial_table_safety_wit_9; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_10 : build_binomial_table_safety_wit_10.
Proof. qcp_open_target build_binomial_table_safety_wit_10; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_11 : build_binomial_table_safety_wit_11.
Proof. qcp_open_target build_binomial_table_safety_wit_11; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_12 : build_binomial_table_safety_wit_12.
Proof. qcp_open_target build_binomial_table_safety_wit_12; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_14 : build_binomial_table_safety_wit_14.
Proof. qcp_open_target build_binomial_table_safety_wit_14; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_1 : build_binomial_table_partial_solve_wit_1.
Proof.
  qcp_open_target build_binomial_table_partial_solve_wit_1.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose total 31 31 coefficients).
  - dump_pre_spatial. lia.
  - rewrite (Znth_indep coefficients total [] inhabitant) by lia.
    sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + total * 31 * sizeof(INT)) 0 31
        (Znth total coefficients inhabitant) 0).
    + dump_pre_spatial. lia.
    + cancel (IntArray2.missing_i choose total 0 31 31 coefficients).
      replace (choose + total * 31 * sizeof(INT)) with
        (choose + total * (31 * sizeof(INT))) by ring.
      cancel (IntArray.missing_i
        (choose + total * (31 * sizeof(INT))) 0 0 31
        (Znth total coefficients inhabitant)).
      entailer!.
      all: try assumption; try lia.
      apply store_int_undef_store_int.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_2 : build_binomial_table_partial_solve_wit_2.
Proof.
  qcp_open_target build_binomial_table_partial_solve_wit_2.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose (total - 1) 31 31 coefficients).
  - dump_pre_spatial. lia.
  - rewrite (Znth_indep coefficients (total - 1) [] inhabitant) by lia.
    sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + (total - 1) * 31 * sizeof(INT)) (picked - 1) 31
        (Znth (total - 1) coefficients inhabitant) 0).
    + dump_pre_spatial. lia.
    + cancel (IntArray2.missing_i choose (total - 1) 0 31 31 coefficients).
      replace (choose + (total - 1) * 31 * sizeof(INT)) with
        (choose + (total - 1) * (31 * sizeof(INT))) by ring.
      cancel (IntArray.missing_i
        (choose + (total - 1) * (31 * sizeof(INT))) (picked - 1) 0 31
        (Znth (total - 1) coefficients inhabitant)).
      entailer!.
      all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_3 : build_binomial_table_partial_solve_wit_3.
Proof.
  qcp_open_target build_binomial_table_partial_solve_wit_3.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose (total - 1) 31 31 coefficients).
  - dump_pre_spatial. lia.
  - rewrite (Znth_indep coefficients (total - 1) [] inhabitant) by lia.
    sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + (total - 1) * 31 * sizeof(INT)) picked 31
        (Znth (total - 1) coefficients inhabitant) 0).
    + dump_pre_spatial. lia.
    + cancel (IntArray2.missing_i choose (total - 1) 0 31 31 coefficients).
      replace (choose + (total - 1) * 31 * sizeof(INT)) with
        (choose + (total - 1) * (31 * sizeof(INT))) by ring.
      cancel (IntArray.missing_i
        (choose + (total - 1) * (31 * sizeof(INT))) picked 0 31
        (Znth (total - 1) coefficients inhabitant)).
      entailer!.
      all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4 : build_binomial_table_partial_solve_wit_4.
Proof.
  unfold build_binomial_table_partial_solve_wit_4.
  intros H count choose coefficients total picked inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  assert (Hbm := BinomialTablePrefix_cell_bounds coefficients total picked
    (total - 1) (picked - 1) (@nil Z) H0 ltac:(lia) ltac:(lia)
    ltac:(left; lia) PreH8).
  assert (Hbp := BinomialTablePrefix_cell_bounds coefficients total picked
    (total - 1) picked (@nil Z) H0 ltac:(lia) ltac:(lia)
    ltac:(left; lia) PreH8).
  repeat apply _derivable1_andp_intros.
  - apply dump_spatial_left. unfold SequenceModulus in Hbm.
    rewrite (Znth_indep coefficients (total - 1) Defaults.inhabitant (@nil Z)) by lia.
    exact (proj1 Hbm).
  - apply dump_spatial_left. unfold SequenceModulus in Hbm.
    rewrite (Znth_indep coefficients (total - 1) Defaults.inhabitant (@nil Z)) by lia.
    exact (proj2 Hbm).
  - apply dump_spatial_left. unfold SequenceModulus in Hbp.
    rewrite (Znth_indep coefficients (total - 1) Defaults.inhabitant (@nil Z)) by lia.
    exact (proj1 Hbp).
  - apply dump_spatial_left. unfold SequenceModulus in Hbp.
    rewrite (Znth_indep coefficients (total - 1) Defaults.inhabitant (@nil Z)) by lia.
    exact (proj2 Hbp).
  - apply dump_spatial_left. exact PreH1.
  - apply dump_spatial_left. exact PreH2.
  - apply dump_spatial_left. exact PreH3.
  - apply dump_spatial_left. exact PreH4.
  - apply dump_spatial_left. exact PreH5.
  - apply dump_spatial_left. exact PreH6.
  - apply dump_spatial_left. exact PreH7.
  - apply dump_spatial_left. exact PreH8.
  - cancel.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_5 : build_binomial_table_partial_solve_wit_5.
Proof.
  qcp_open_target build_binomial_table_partial_solve_wit_5.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose total 31 31 coefficients).
  - dump_pre_spatial. lia.
  - rewrite (Znth_indep coefficients total [] inhabitant) by lia.
    sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + total * 31 * sizeof(INT)) picked 31
        (Znth total coefficients inhabitant) 0).
    + dump_pre_spatial. lia.
    + cancel (IntArray2.missing_i choose total 0 31 31 coefficients).
      replace (choose + total * 31 * sizeof(INT)) with
        (choose + total * (31 * sizeof(INT))) by ring.
      cancel (IntArray.missing_i
        (choose + total * (31 * sizeof(INT))) picked 0 31
        (Znth total coefficients inhabitant)).
      entailer!.
      all: try assumption; try lia.
      apply store_int_undef_store_int.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_6 : build_binomial_table_partial_solve_wit_6.
Proof.
  qcp_open_target build_binomial_table_partial_solve_wit_6.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose total 31 31 coefficients).
  - dump_pre_spatial. lia.
  - rewrite (Znth_indep coefficients total [] inhabitant) by lia.
    sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + total * 31 * sizeof(INT)) total 31
        (Znth total coefficients inhabitant) 0).
    + dump_pre_spatial. lia.
    + cancel (IntArray2.missing_i choose total 0 31 31 coefficients).
      replace (choose + total * 31 * sizeof(INT)) with
        (choose + total * (31 * sizeof(INT))) by ring.
      cancel (IntArray.missing_i
        (choose + total * (31 * sizeof(INT))) total 0 31
        (Znth total coefficients inhabitant)).
      entailer!.
      all: try assumption; try lia.
      apply store_int_undef_store_int.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_1 : build_weight_powers_safety_wit_1.
Proof. qcp_open_target build_weight_powers_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_2 : build_weight_powers_safety_wit_2.
Proof. qcp_open_target build_weight_powers_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_3 : build_weight_powers_safety_wit_3.
Proof. qcp_open_target build_weight_powers_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_4 : build_weight_powers_safety_wit_4.
Proof. qcp_open_target build_weight_powers_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_5 : build_weight_powers_safety_wit_5.
Proof. qcp_open_target build_weight_powers_safety_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_6 : build_weight_powers_safety_wit_6.
Proof. qcp_open_target build_weight_powers_safety_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_7 : build_weight_powers_safety_wit_7.
Proof. qcp_open_target build_weight_powers_safety_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_safety_wit_9 : build_weight_powers_safety_wit_9.
Proof. qcp_open_target build_weight_powers_safety_wit_9; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_1 : build_weight_powers_partial_solve_wit_1.
Proof.
  qcp_open_target build_weight_powers_partial_solve_wit_1.
  prop_apply (IntArray.full_Zlength weights (last_exponent + 1) values). Intros.
  sep_apply_l_atomic
    (IntArray.full_split_to_missing_i weights exponent
      (last_exponent + 1) values 0).
  - dump_pre_spatial. lia.
  - entailer!.
    all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_2 : build_weight_powers_partial_solve_wit_2.
Proof.
  qcp_open_target build_weight_powers_partial_solve_wit_2.
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values). Intros.
  replace (Znth exponent power_values Defaults.inhabitant) with
    (Znth exponent power_values (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i powers exponent 101 31 power_values).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (powers + exponent * 31 * sizeof(INT)) 0 31
        (Znth exponent power_values (@nil Z)) 0).
    + dump_pre_spatial. lia.
    + replace (powers + exponent * 31 * sizeof(INT)) with
        (powers + exponent * (31 * sizeof(INT))) by ring.
      entailer!.
      all: try assumption; try lia; try cancel.
      apply store_int_undef_store_int.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_3 : build_weight_powers_partial_solve_wit_3.
Proof.
  qcp_open_target build_weight_powers_partial_solve_wit_3.
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values). Intros.
  replace (Znth exponent power_values Defaults.inhabitant) with
    (Znth exponent power_values (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i powers exponent 101 31 power_values).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (powers + exponent * 31 * sizeof(INT)) (picked - 1) 31
        (Znth exponent power_values (@nil Z)) 0).
    + dump_pre_spatial. lia.
    + replace (powers + exponent * 31 * sizeof(INT)) with
        (powers + exponent * (31 * sizeof(INT))) by ring.
      entailer!.
      all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_4 : build_weight_powers_partial_solve_wit_4.
Proof.
  unfold build_weight_powers_partial_solve_wit_4.
  intros H values last_exponent count weights powers power_values exponent picked weight inhabitant PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14.
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values). Intros.
  assert (Hpref := PreH14 exponent (picked - 1) ltac:(lia) ltac:(lia)
    ltac:(right; split; [lia | lia])).
  unfold TwoIndex in Hpref.
  rewrite (Znth_indep power_values exponent [] Defaults.inhabitant) in Hpref
    by lia.
  pose proof (Z.mod_pos_bound (Znth exponent values 0 ^ (picked - 1))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hb.
  assert (HcellLo : 0 <=
      Znth (picked - 1) (Znth exponent power_values Defaults.inhabitant) 0).
  { rewrite Hpref. exact (proj1 Hb). }
  assert (HcellHi :
      Znth (picked - 1) (Znth exponent power_values Defaults.inhabitant) 0 <
      SequenceModulus).
  { rewrite Hpref. exact (proj2 Hb). }
  repeat apply _derivable1_andp_intros.
  - apply dump_spatial_left. exact HcellLo.
  - apply dump_spatial_left. unfold SequenceModulus in HcellHi. exact HcellHi.
  - apply dump_spatial_left. lia.
  - apply dump_spatial_left. exact PreH13.
  - apply dump_spatial_left. exact PreH1.
  - apply dump_spatial_left. exact PreH2.
  - apply dump_spatial_left. exact PreH3.
  - apply dump_spatial_left. exact PreH4.
  - apply dump_spatial_left. exact PreH5.
  - apply dump_spatial_left. exact PreH6.
  - apply dump_spatial_left. exact PreH7.
  - apply dump_spatial_left. exact PreH8.
  - apply dump_spatial_left. exact PreH9.
  - apply dump_spatial_left. exact PreH10.
  - apply dump_spatial_left. exact PreH11.
  - apply dump_spatial_left. exact PreH12.
  - apply dump_spatial_left. exact PreH13.
  - apply dump_spatial_left. exact PreH14.
  - cancel.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_5 : build_weight_powers_partial_solve_wit_5.
Proof.
  qcp_open_target build_weight_powers_partial_solve_wit_5.
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values). Intros.
  assert (Hpre : retval =
      ((Znth (picked - 1) (Znth exponent power_values (@nil Z)) 0 * weight) %
      998244353)).
  { rewrite (Znth_indep power_values exponent Defaults.inhabitant (@nil Z))
      in PreH1 by lia.
    exact PreH1. }
  replace (Znth exponent power_values Defaults.inhabitant) with
    (Znth exponent power_values (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i powers exponent 101 31 power_values).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (powers + exponent * 31 * sizeof(INT)) picked 31
        (Znth exponent power_values (@nil Z)) 0).
    + dump_pre_spatial. lia.
    + replace (powers + exponent * 31 * sizeof(INT)) with
        (powers + exponent * (31 * sizeof(INT))) by ring.
      entailer!.
      all: try assumption; try lia; try cancel.
      apply store_int_undef_store_int.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_1 : evaluate_carry_bits_safety_wit_1.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_2 : evaluate_carry_bits_safety_wit_2.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_3 : evaluate_carry_bits_safety_wit_3.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_4 : evaluate_carry_bits_safety_wit_4.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_5 : evaluate_carry_bits_safety_wit_5.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_6 : evaluate_carry_bits_safety_wit_6.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_7 : evaluate_carry_bits_safety_wit_7.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_8 : evaluate_carry_bits_safety_wit_8.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_8; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_safety_wit_9 : evaluate_carry_bits_safety_wit_9.
Proof. qcp_open_target evaluate_carry_bits_safety_wit_9; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_carry_bits_partial_solve_wit_1 : evaluate_carry_bits_partial_solve_wit_1.
Proof. qcp_open_target evaluate_carry_bits_partial_solve_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_1 : evaluate_sequence_polynomial_safety_wit_1.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_2 : evaluate_sequence_polynomial_safety_wit_2.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_3 : evaluate_sequence_polynomial_safety_wit_3.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_4 : evaluate_sequence_polynomial_safety_wit_4.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_5 : evaluate_sequence_polynomial_safety_wit_5.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_6 : evaluate_sequence_polynomial_safety_wit_6.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_7 : evaluate_sequence_polynomial_safety_wit_7.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_8 : evaluate_sequence_polynomial_safety_wit_8.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_8; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_10 : evaluate_sequence_polynomial_safety_wit_10.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_10; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_12 : evaluate_sequence_polynomial_safety_wit_12.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_12; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_14 : evaluate_sequence_polynomial_safety_wit_14.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_14; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_15 : evaluate_sequence_polynomial_safety_wit_15.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_15; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_16 : evaluate_sequence_polynomial_safety_wit_16.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_16; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_17 : evaluate_sequence_polynomial_safety_wit_17.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_17; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_18 : evaluate_sequence_polynomial_safety_wit_18.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_18; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_19 : evaluate_sequence_polynomial_safety_wit_19.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_19; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_20 : evaluate_sequence_polynomial_safety_wit_20.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_20; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_21 : evaluate_sequence_polynomial_safety_wit_21.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_21; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_22 : evaluate_sequence_polynomial_safety_wit_22.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_22; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_23 : evaluate_sequence_polynomial_safety_wit_23.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_23; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_24 : evaluate_sequence_polynomial_safety_wit_24.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_24; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_25 : evaluate_sequence_polynomial_safety_wit_25.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_25; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_26 : evaluate_sequence_polynomial_safety_wit_26.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_26; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_27 : evaluate_sequence_polynomial_safety_wit_27.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_27; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_28 : evaluate_sequence_polynomial_safety_wit_28.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_28; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_29 : evaluate_sequence_polynomial_safety_wit_29.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_29; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_30 : evaluate_sequence_polynomial_safety_wit_30.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_30; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_31 : evaluate_sequence_polynomial_safety_wit_31.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_31; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_32 : evaluate_sequence_polynomial_safety_wit_32.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_32; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_34 : evaluate_sequence_polynomial_safety_wit_34.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_34; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_36 : evaluate_sequence_polynomial_safety_wit_36.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_36; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_38 : evaluate_sequence_polynomial_safety_wit_38.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_38; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_40 : evaluate_sequence_polynomial_safety_wit_40.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_40; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_42 : evaluate_sequence_polynomial_safety_wit_42.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_42; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_43 : evaluate_sequence_polynomial_safety_wit_43.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_43; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_44 : evaluate_sequence_polynomial_safety_wit_44.
Proof. qcp_open_target evaluate_sequence_polynomial_safety_wit_44; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_6 : evaluate_sequence_polynomial_entail_wit_6.
Proof.
  qcp_open_target evaluate_sequence_polynomial_entail_wit_6.
  Exists table.
  entailer!.
  all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_1 : evaluate_sequence_polynomial_partial_solve_wit_1.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_1.
  intros H coefficients power_values count last_exponent point choose powers evaluations table terminal used carry PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  assert (Hcarry15 : carry <= 15).
  { pose proof (Z.quot_div_nonneg used 2 ltac:(lia) ltac:(lia)) as Hqdiv.
    pose proof (Z.div_le_upper_bound used 2 15 ltac:(lia) ltac:(lia)) as Hdiv.
    assert (Hpre : carry <= Z.div used 2).
    { rewrite <- Hqdiv. exact PreH2. }
    lia. }
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; exact Hcarry15);
       try (apply dump_spatial_left; lia);
       try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_2 : evaluate_sequence_polynomial_partial_solve_wit_2.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_2.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal used carry retval inhabitant_planes inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
  rewrite !Z.mul_assoc.
  prop_apply (IntArray3.full_Zlength evaluations 102 31 31 table). Intros.
  replace (Znth terminal table (Defaults.inhabitant : list (list Z))) with
    (Znth terminal table (@nil (list Z))) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray3.full_split_to_missing_i evaluations terminal 102 31 31 table).
  - dump_pre_spatial. lia.
  - change
      (IntArray3.PlaneArray.full
        (IntArray3.plane_addr evaluations 31 31 terminal) 31 31
        (Znth terminal table (@nil (list Z)))) with
      (IntArray2.full
        (evaluations + terminal * 31 * 31 * sizeof(INT)) 31 31
        (Znth terminal table (@nil (list Z)))).
    prop_apply
      (IntArray2.full_Zlength
        (evaluations + terminal * 31 * 31 * sizeof(INT)) 31 31
        (Znth terminal table (@nil (list Z)))). Intros.
    replace (Znth used (Znth terminal table (@nil (list Z)))
      (Defaults.inhabitant : list Z)) with
      (Znth used (Znth terminal table (@nil (list Z))) (@nil Z)) by
      (symmetry; apply Znth_indep; lia).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i
        (evaluations + terminal * 31 * 31 * sizeof(INT)) used 31 31
        (Znth terminal table (@nil (list Z)))).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.full_split_to_missing_i
          (evaluations + terminal * 31 * 31 * sizeof(INT) + used * 31 * sizeof(INT))
          carry 31
          (Znth used (Znth terminal table (@nil (list Z))) (@nil Z)) 0).
      * dump_pre_spatial. lia.
      * entailer!.
        all: try assumption; try lia; try cancel.
        apply store_int_undef_store_int.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_3 : evaluate_sequence_polynomial_partial_solve_wit_3.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_3.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal used carry inhabitant_planes inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19.
  rewrite !Z.mul_assoc.
  prop_apply (IntArray3.full_Zlength evaluations 102 31 31 table). Intros.
  replace (Znth terminal table (Defaults.inhabitant : list (list Z))) with
    (Znth terminal table (@nil (list Z))) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray3.full_split_to_missing_i evaluations terminal 102 31 31 table).
  - dump_pre_spatial. lia.
  - change
      (IntArray3.PlaneArray.full
        (IntArray3.plane_addr evaluations 31 31 terminal) 31 31
        (Znth terminal table (@nil (list Z)))) with
      (IntArray2.full
        (evaluations + terminal * 31 * 31 * sizeof(INT)) 31 31
        (Znth terminal table (@nil (list Z)))).
    prop_apply
      (IntArray2.full_Zlength
        (evaluations + terminal * 31 * 31 * sizeof(INT)) 31 31
        (Znth terminal table (@nil (list Z)))). Intros.
    replace (Znth used (Znth terminal table (@nil (list Z)))
      (Defaults.inhabitant : list Z)) with
      (Znth used (Znth terminal table (@nil (list Z))) (@nil Z)) by
      (symmetry; apply Znth_indep; lia).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i
        (evaluations + terminal * 31 * 31 * sizeof(INT)) used 31 31
        (Znth terminal table (@nil (list Z)))).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.full_split_to_missing_i
          (evaluations + terminal * 31 * 31 * sizeof(INT) + used * 31 * sizeof(INT))
          carry 31
          (Znth used (Znth terminal table (@nil (list Z))) (@nil Z)) 0).
      * dump_pre_spatial. lia.
      * entailer!.
        all: try assumption; try lia; try cancel.
        apply store_int_undef_store_int.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_4 : evaluate_sequence_polynomial_partial_solve_wit_4.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_4.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked bits next_carry value inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29.
  rewrite !Z.mul_assoc.
  prop_apply (IntArray2.full_Zlength choose 31 31 coefficients). Intros.
  replace (Znth (count - used) coefficients (Defaults.inhabitant : list Z)) with
    (Znth (count - used) coefficients (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i choose (count - used)
      31 31 coefficients).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (choose + (count - used) * 31 * sizeof(INT)) picked 31
        (Znth (count - used) coefficients (@nil Z)) 0).
    + dump_pre_spatial. lia.
    + entailer!.
      all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_5 : evaluate_sequence_polynomial_partial_solve_wit_5.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_5.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked bits next_carry value inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29.
  rewrite !Z.mul_assoc.
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values). Intros.
  replace (Znth exponent power_values (Defaults.inhabitant : list Z)) with
    (Znth exponent power_values (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray2.full_split_to_missing_i powers exponent 101 31 power_values).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (IntArray.full_split_to_missing_i
        (powers + exponent * 31 * sizeof(INT)) picked 31
        (Znth exponent power_values (@nil Z)) 0).
    + dump_pre_spatial. lia.
    + entailer!.
      all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6 : evaluate_sequence_polynomial_partial_solve_wit_6.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_6.
  intros Hpure coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked bits next_carry value inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29.
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p Hcoef.
  prop_apply_p (IntArray2.full_Zlength powers 101 31 power_values).
  Intros_p Hpow.
  replace (Znth exponent power_values (Defaults.inhabitant : list Z)) with
    (Znth exponent power_values (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  replace (Znth (count - used) coefficients (Defaults.inhabitant : list Z)) with
    (Znth (count - used) coefficients (@nil Z)) by
    (symmetry; apply Znth_indep; lia).
  unfold WeightPowerTableConsistent in PreH11.
  assert (Hpb := WeightPowerTablePrefix_cell_bounds power_values
    (EvaluationWeights power_values last_exponent) count
    (last_exponent + 1) 0 exponent picked (@nil Z)
    Hpow ltac:(lia) ltac:(lia) ltac:(left; lia) PreH11).
  assert (Hcb := BinomialTablePrefix_cell_bounds coefficients
    (count + 1) 0 (count - used) picked (@nil Z)
    Hcoef ltac:(lia) ltac:(lia) ltac:(left; lia) PreH10).
  unfold SequenceModulus in Hpb, Hcb.
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; exact (proj2 Hpb));
       try (apply dump_spatial_left; exact (proj1 Hpb));
       try (apply dump_spatial_left; exact (proj2 Hcb));
       try (apply dump_spatial_left; exact (proj1 Hcb));
       try (apply dump_spatial_left; lia); try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_7 : evaluate_sequence_polynomial_partial_solve_wit_7.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_7.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked bits next_carry value retval inhabitant_rows inhabitant_planes PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32.
  rewrite !Z.mul_assoc.
  prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table).
  Intros_p Htable.
  replace (Znth (exponent + 1) table (Defaults.inhabitant : list (list Z))) with
    (Znth (exponent + 1) table (@nil (list Z))) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray3.full_split_to_missing_i evaluations (exponent + 1)
      102 31 31 table).
  - dump_pre_spatial. lia.
  - change
      (IntArray3.PlaneArray.full
        (IntArray3.plane_addr evaluations 31 31 (exponent + 1)) 31 31
        (Znth (exponent + 1) table (@nil (list Z)))) with
      (IntArray2.full
        (evaluations + (exponent + 1) * 31 * 31 * sizeof(INT)) 31 31
        (Znth (exponent + 1) table (@nil (list Z)))).
    prop_apply_p
      (IntArray2.full_Zlength
        (evaluations + (exponent + 1) * 31 * 31 * sizeof(INT)) 31 31
        (Znth (exponent + 1) table (@nil (list Z)))). Intros_p Hplane.
    replace (Znth (used + picked) (Znth (exponent + 1) table (@nil (list Z)))
      (Defaults.inhabitant : list Z)) with
      (Znth (used + picked) (Znth (exponent + 1) table (@nil (list Z))) (@nil Z)) by
      (symmetry; apply Znth_indep; lia).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i
        (evaluations + (exponent + 1) * 31 * 31 * sizeof(INT)) (used + picked)
        31 31 (Znth (exponent + 1) table (@nil (list Z)))).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.full_split_to_missing_i
          (evaluations + (exponent + 1) * 31 * 31 * sizeof(INT) +
            (used + picked) * 31 * sizeof(INT)) next_carry 31
          (Znth (used + picked) (Znth (exponent + 1) table (@nil (list Z))) (@nil Z)) 0).
      * dump_pre_spatial. lia.
      * entailer!.
        all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_8 : evaluate_sequence_polynomial_partial_solve_wit_8.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_8.
  intros Hpure coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked bits next_carry value retval inhabitant_rows inhabitant_planes PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32.
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; lia);
       try cancel.
  all:
    prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table);
    Intros_p Htable;
    sep_apply_l_atomic
      (IntArray3.full_split_to_missing_i evaluations (exponent + 1)
        102 31 31 table);
    [ dump_pre_spatial; lia |
      prop_apply_p
        (IntArray2.full_Zlength
          (evaluations + (exponent + 1) * 31 * 31 * sizeof(INT)) 31 31
          (Znth (exponent + 1) table (@nil (list Z))));
      Intros_p Hplane;
      assert (HncDiv : next_carry <= Z.div (used + picked) 2) by
        (pose proof (Z.quot_div_nonneg (used + picked) 2 ltac:(lia) ltac:(lia)) as Hqdiv;
         rewrite Hqdiv in PreH27; exact PreH27);
      assert (Hcell := EvaluationTableProgress_cell_bounds table count
        last_exponent point (EvaluationWeights power_values last_exponent)
        exponent used carry (exponent + 1) (used + picked) next_carry
        (@inhabitant (list (list Z)) inhabitant_planes)
        (@inhabitant (list Z) inhabitant_rows) Htable Hplane
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(left; lia) PreH32);
      replace (bits ÷ 2) with next_carry by lia;
      unfold SequenceModulus in Hcell;
      apply dump_spatial_left;
      match goal with
      | |- 0 <= _ => exact (proj1 Hcell)
      | |- _ < 998244353 => exact (proj2 Hcell)
      end ].
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_9 : evaluate_sequence_polynomial_partial_solve_wit_9.
Proof. qcp_open_target evaluate_sequence_polynomial_partial_solve_wit_9; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_10 : evaluate_sequence_polynomial_partial_solve_wit_10.
Proof. qcp_open_target evaluate_sequence_polynomial_partial_solve_wit_10; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_11 : evaluate_sequence_polynomial_partial_solve_wit_11.
Proof. qcp_open_target evaluate_sequence_polynomial_partial_solve_wit_11; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_12 : evaluate_sequence_polynomial_partial_solve_wit_12.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_12.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal exponent used carry picked value inhabitant_planes inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25.
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; lia);
       try cancel.
  prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table).
  Intros_p Htable.
  replace (Znth exponent table (@inhabitant (list (list Z)) inhabitant_planes)) with
    (Znth exponent table (@nil (list Z))) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray3.full_split_to_missing_i evaluations exponent
      102 31 31 table).
  - dump_pre_spatial. lia.
  - change
      (IntArray3.PlaneArray.full
        (IntArray3.plane_addr evaluations 31 31 exponent) 31 31
        (Znth exponent table (@nil (list Z)))) with
      (IntArray2.full
        (evaluations + exponent * 31 * 31 * sizeof(INT)) 31 31
        (Znth exponent table (@nil (list Z)))).
    prop_apply_p
      (IntArray2.full_Zlength
        (evaluations + exponent * 31 * 31 * sizeof(INT)) 31 31
        (Znth exponent table (@nil (list Z)))). Intros_p Hplane.
    replace (evaluations + exponent * 31 * 31 * sizeof(INT)) with
      (evaluations + exponent * (31 * (31 * sizeof(INT)))) by ring.
    replace (Znth used (Znth exponent table (@nil (list Z)))
      (@inhabitant (list Z) inhabitant_rows)) with
      (Znth used (Znth exponent table (@nil (list Z))) (@nil Z)) by
      (symmetry; apply Znth_indep; lia).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i
        (evaluations + exponent * (31 * (31 * sizeof(INT)))) used
        31 31 (Znth exponent table (@nil (list Z)))).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.full_split_to_missing_i
          ((evaluations + exponent * (31 * (31 * sizeof(INT)))) +
            used * 31 * sizeof(INT)) carry 31
          (Znth used (Znth exponent table (@nil (list Z))) (@nil Z)) 0).
      * dump_pre_spatial. lia.
      * replace
          ((evaluations + exponent * (31 * (31 * sizeof(INT)))) +
            used * 31 * sizeof(INT)) with
          ((evaluations + exponent * (31 * (31 * sizeof(INT)))) +
            used * (31 * sizeof(INT))) by ring.
        entailer!.
        all: try assumption; try lia; try cancel;
             try apply store_int_undef_store_int.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_13 : evaluate_sequence_polynomial_partial_solve_wit_13.
Proof.
  unfold evaluate_sequence_polynomial_partial_solve_wit_13.
  intros coefficients power_values count last_exponent point choose powers evaluations table terminal exponent inhabitant_planes inhabitant_rows PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15.
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; lia);
       try cancel.
  prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table).
  Intros_p Htable.
  replace (Znth 0 table (@inhabitant (list (list Z)) inhabitant_planes)) with
    (Znth 0 table (@nil (list Z))) by
    (symmetry; apply Znth_indep; lia).
  sep_apply_l_atomic
    (IntArray3.full_split_to_missing_i evaluations 0 102 31 31 table).
  - dump_pre_spatial. lia.
  - change
      (IntArray3.PlaneArray.full
        (IntArray3.plane_addr evaluations 31 31 0) 31 31
        (Znth 0 table (@nil (list Z)))) with
      (IntArray2.full
        (evaluations + 0 * 31 * 31 * sizeof(INT)) 31 31
        (Znth 0 table (@nil (list Z)))).
    prop_apply_p
      (IntArray2.full_Zlength
        (evaluations + 0 * 31 * 31 * sizeof(INT)) 31 31
        (Znth 0 table (@nil (list Z)))). Intros_p Hplane.
    replace (evaluations + 0 * 31 * 31 * sizeof(INT)) with
      (evaluations + 0 * (31 * (31 * sizeof(INT)))) by ring.
    replace (Znth 0 (Znth 0 table (@nil (list Z)))
      (@inhabitant (list Z) inhabitant_rows)) with
      (Znth 0 (Znth 0 table (@nil (list Z))) (@nil Z)) by
      (symmetry; apply Znth_indep; lia).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i
        (evaluations + 0 * (31 * (31 * sizeof(INT)))) 0
        31 31 (Znth 0 table (@nil (list Z)))).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic
        (IntArray.full_split_to_missing_i
          ((evaluations + 0 * (31 * (31 * sizeof(INT)))) +
            0 * 31 * sizeof(INT)) 0 31
          (Znth 0 (Znth 0 table (@nil (list Z))) (@nil Z)) 0).
      * dump_pre_spatial. lia.
      * replace
          ((evaluations + 0 * (31 * (31 * sizeof(INT)))) +
            0 * 31 * sizeof(INT)) with
          ((evaluations + 0 * (31 * (31 * sizeof(INT)))) +
            0 * (31 * sizeof(INT))) by ring.
        entailer!.
        all: try assumption; try lia; try cancel.
Qed.

Lemma proof_of_evaluate_degree_filter_safety_wit_1 : evaluate_degree_filter_safety_wit_1.
Proof. qcp_open_target evaluate_degree_filter_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_degree_filter_safety_wit_2 : evaluate_degree_filter_safety_wit_2.
Proof. qcp_open_target evaluate_degree_filter_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_degree_filter_safety_wit_3 : evaluate_degree_filter_safety_wit_3.
Proof. qcp_open_target evaluate_degree_filter_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_degree_filter_safety_wit_4 : evaluate_degree_filter_safety_wit_4.
Proof. qcp_open_target evaluate_degree_filter_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_degree_filter_partial_solve_wit_1 : evaluate_degree_filter_partial_solve_wit_1.
Proof. qcp_open_target evaluate_degree_filter_partial_solve_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_evaluate_degree_filter_partial_solve_wit_2 : evaluate_degree_filter_partial_solve_wit_2.
Proof. qcp_open_target evaluate_degree_filter_partial_solve_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_1 : valid_sequence_weight_safety_wit_1.
Proof. qcp_open_target valid_sequence_weight_safety_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_2 : valid_sequence_weight_safety_wit_2.
Proof. qcp_open_target valid_sequence_weight_safety_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_3 : valid_sequence_weight_safety_wit_3.
Proof. qcp_open_target valid_sequence_weight_safety_wit_3; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_4 : valid_sequence_weight_safety_wit_4.
Proof. qcp_open_target valid_sequence_weight_safety_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_5 : valid_sequence_weight_safety_wit_5.
Proof. qcp_open_target valid_sequence_weight_safety_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_6 : valid_sequence_weight_safety_wit_6.
Proof. qcp_open_target valid_sequence_weight_safety_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_7 : valid_sequence_weight_safety_wit_7.
Proof. qcp_open_target valid_sequence_weight_safety_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_8 : valid_sequence_weight_safety_wit_8.
Proof. qcp_open_target valid_sequence_weight_safety_wit_8; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_10 : valid_sequence_weight_safety_wit_10.
Proof. qcp_open_target valid_sequence_weight_safety_wit_10; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_1 : valid_sequence_weight_partial_solve_wit_1.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_1; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_2 : valid_sequence_weight_partial_solve_wit_2.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_2; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_3 : valid_sequence_weight_partial_solve_wit_3.
Proof.
  unfold valid_sequence_weight_partial_solve_wit_3.
  intros Hpure values count last_exponent limit weights choose powers evaluations coefficients power_values table index point inverse_point total PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20.
  assert (Hconsistent : WeightPowerTableConsistent power_values
      last_exponent count) by
    (apply WeightPowerTablePrefix_consistent with (values := values);
     try assumption; try lia).
  repeat apply _derivable1_andp_intros.
  all: try (apply dump_spatial_left; assumption);
       try (apply dump_spatial_left; lia);
       try cancel.
  entailer!.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_4 : valid_sequence_weight_partial_solve_wit_4.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_4; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_5 : valid_sequence_weight_partial_solve_wit_5.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_5; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_6 : valid_sequence_weight_partial_solve_wit_6.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_6; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_7 : valid_sequence_weight_partial_solve_wit_7.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_7; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_8 : valid_sequence_weight_partial_solve_wit_8.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_8; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_9 : valid_sequence_weight_partial_solve_wit_9.
Proof. qcp_open_target valid_sequence_weight_partial_solve_wit_9; entailer!.
  all: try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_build_binomial_table_safety_wit_13 : build_binomial_table_safety_wit_13.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_build_binomial_table_safety_wit_15 : build_binomial_table_safety_wit_15.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_build_weight_powers_safety_wit_8 : build_weight_powers_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_build_weight_powers_safety_wit_10 : build_weight_powers_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_9 : evaluate_sequence_polynomial_safety_wit_9.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_11 : evaluate_sequence_polynomial_safety_wit_11.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_13 : evaluate_sequence_polynomial_safety_wit_13.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_33 : evaluate_sequence_polynomial_safety_wit_33.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_35 : evaluate_sequence_polynomial_safety_wit_35.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_37 : evaluate_sequence_polynomial_safety_wit_37.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_39 : evaluate_sequence_polynomial_safety_wit_39.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_sequence_polynomial_safety_wit_41 : evaluate_sequence_polynomial_safety_wit_41.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_evaluate_degree_filter_safety_wit_5 : evaluate_degree_filter_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_valid_sequence_weight_safety_wit_9 : valid_sequence_weight_safety_wit_9.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.
