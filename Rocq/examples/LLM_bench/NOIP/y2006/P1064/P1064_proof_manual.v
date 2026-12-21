From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Import P1064_goal.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1064 Require Import P1064_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1064.P1064_lib.
Local Open Scope sac.

Lemma proof_of_maximize_shopping_value_safety_wit_71_split_goal_1 : maximize_shopping_value_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH42 item (money - (main_cost + second_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_71_split_goal_2 : maximize_shopping_value_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH42 item (money - (main_cost + second_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_71 : maximize_shopping_value_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_73_split_goal_1 : maximize_shopping_value_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH43 item (money - ((main_cost + first_cost) + second_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_73_split_goal_2 : maximize_shopping_value_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH43 item (money - ((main_cost + first_cost) + second_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_73 : maximize_shopping_value_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_75_split_goal_1 : maximize_shopping_value_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH42 item (money - (main_cost + first_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_75_split_goal_2 : maximize_shopping_value_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH42 item (money - (main_cost + first_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_75 : maximize_shopping_value_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_77_split_goal_1 : maximize_shopping_value_safety_wit_77_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH43 item (money - (main_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_77_split_goal_2 : maximize_shopping_value_safety_wit_77_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH43 item (money - (main_cost))%Z
    ltac:(repeat split; try lia; left; lia)) as [entry_nonnegative entry_upper].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_safety_wit_77 : maximize_shopping_value_safety_wit_77.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_77_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_safety_wit_77_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1_split_goal_1 : maximize_shopping_value_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1_split_goal_2 : maximize_shopping_value_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold ShoppingTable; intros r money Hr Hmoney Hdone; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1_split_goal_3 : maximize_shopping_value_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (Z.quot_pos budget 10 ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1_split_goal_4 : maximize_shopping_value_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change (Z.quot budget 10 <= Z.quot 32000 10); apply Z.quot_le_mono; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1_split_goal_5 : maximize_shopping_value_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Z.quot_pos; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_1 : maximize_shopping_value_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_1_split_goal_5.


Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_2 : maximize_shopping_value_entail_wit_2.
Proof.
  unfold maximize_shopping_value_entail_wit_2. left.
  intros data budget item_count items dp table capacity money inst
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14.
  set (updated := replace_Znth 0 (replace_Znth money 0 (Znth 0 table (@inhabitant _ inst))) table).
  prop_apply_p (IntArray2.full_Zlength dp 61 3201 updated). Intros_p Hrows.
  Exists updated. split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: unfold updated in *; destruct table as [|row tail];
      [rewrite Zlength_replace_Znth, Zlength_nil in Hrows; lia |].
    + unfold ShoppingTable in *. intros r m Hr Hm Hdone.
      assert (r = 0) by lia. subst r.
      assert (Hempty : ShoppingMaximum data item_count 0 (m * 10) 0).
      { apply (shopping_root_zero__base_row _ _ _ (@inhabitant _ inst)); [lia |].
        intros i Hi. specialize (PreH9 i Hi). tauto. }
      change (ShoppingMaximum data item_count 0 (m * 10)
        (Znth m (replace_Znth money 0 row) 0)).
      rewrite shopping_nth_zero_update__base_row by lia.
      destruct (Z.eq_dec m money) as [-> | Hneq]; [exact Hempty |].
      apply (PreH13 0 m); [lia | lia | right; lia].
    + intros r m Hbounds. assert (r = 0) by lia. subst r.
      change (0 <= Znth m (replace_Znth money 0 row) 0 /\
              Znth m (replace_Znth money 0 row) 0 <= 150000 * 0).
      rewrite shopping_nth_zero_update__base_row by lia.
      destruct (Z.eq_dec m money) as [-> | Hneq]; [lia |].
      exact (PreH14 0 m ltac:(lia)).
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_3_split_goal_1 : maximize_shopping_value_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply PreH14; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_3_split_goal_2 : maximize_shopping_value_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite <- PreH6; unfold ShoppingTable in *; intros r m Hr Hm Hstep; apply PreH13; [lia|lia|right; lia].
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_3 : maximize_shopping_value_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_3_split_goal_2.


Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_4_split_goal_1 : maximize_shopping_value_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ShoppingAttachments, shopping_attachments, ZRange.Zrange. repeat split.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_4_split_goal_2 : maximize_shopping_value_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH10 item ltac:(lia)) as [[[[[[[Hlo Hhi] Hmultiple] Himp_lo] Himp_hi] Hparent_lo] Hparent_hi] Hparent].
  pose proof (attachment_cost_bound__attachment_scan (Znth 0 (Znth item data (@inhabitant (list Z) ltac:(assumption))) 0) ltac:(lia)) as Hcost.
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_4_split_goal_3 : maximize_shopping_value_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH10 item ltac:(lia)) as [[[[[[[Hlo Hhi] Hmultiple] Himp_lo] Himp_hi] Hparent_lo] Hparent_hi] Hparent].
  pose proof (attachment_cost_bound__attachment_scan (Znth 0 (Znth item data (@inhabitant (list Z) ltac:(assumption))) 0) ltac:(lia)) as Hcost.
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_4 : maximize_shopping_value_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_4_split_goal_3.



Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_5_1 : maximize_shopping_value_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength items 60 3 data).
  Intros_p Hshape.
  Exists table.
  split_pure_spatial.
  - cancel.
  - pose proof (PreH11 attachment ltac:(lia)) as [[[[[[[Hlo Hhi] Hmultiple] Himp_lo] Himp_hi] Hparent_lo] Hparent_hi] Hparent].
    pose proof (attachment_cost_bound__attachment_scan (Znth 0 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0) ltac:(lia)) as Hcost.
    assert (Hvalue :
      0 <= Znth 0 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0 *
           Znth 1 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0 <= 50000) by nia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hprice : forall j, 0 <= j < item_count ->
                       0 <= shopping_price data j <= 10000).
    { intros j Hj.
      unfold shopping_price.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) j) by lia.
      pose proof (PreH11 j ltac:(lia)) as [[[[[[[Hlower Hupper] _] _] _] _] _] _].
      lia. }
    assert (Htriple : forall a b c, 0 <= a < b -> b < c < item_count ->
                       shopping_parent data a = shopping_parent data b ->
                       shopping_parent data b = shopping_parent data c ->
                       shopping_parent data a = 0).
    { intros a b c Hab Hbc.
      unfold shopping_parent.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) a) by lia.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) b) by lia.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) c) by lia.
      intros Heq1 Heq2. apply (PreH12 a b c). intuition lia. }
    assert (Hrow := attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) attachment ltac:(lia)).
    assert (Hmatch : shopping_parent data attachment = item + 1).
    { unfold shopping_parent. rewrite <- Hrow. lia. }
    pose proof (shopping_attachment_update__attachment_scan
      data item_count item attachment first_cost first_value second_cost second_value
      Htriple Hprice ltac:(lia) ltac:(lia) PreH33) as Hnext.
    assert (Hmatched : Z.eqb (shopping_parent data attachment) (item + 1) = true).
    { apply Z.eqb_eq. exact Hmatch. }
    rewrite Hmatched in Hnext.
    assert (Hsentinel : Z.eqb first_cost 3201 = true).
    { apply Z.eqb_eq. lia. }
    rewrite Hsentinel in Hnext.
    unfold shopping_value, shopping_price in Hnext.
    rewrite <- Hrow in Hnext.
    rewrite <- Z.quot_div_nonneg in Hnext by lia.
    exact Hnext.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_5_2 : maximize_shopping_value_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength items 60 3 data).
  Intros_p Hshape.
  Exists table.
  split_pure_spatial.
  - cancel.
  - pose proof (PreH11 attachment ltac:(lia)) as [[[[[[[Hlo Hhi] Hmultiple] Himp_lo] Himp_hi] Hparent_lo] Hparent_hi] Hparent].
    pose proof (attachment_cost_bound__attachment_scan (Znth 0 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0) ltac:(lia)) as Hcost.
    assert (Hvalue :
      0 <= Znth 0 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0 *
           Znth 1 (Znth attachment data (@inhabitant (list Z) ltac:(assumption))) 0 <= 50000) by nia.
    split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hprice : forall j, 0 <= j < item_count ->
                       0 <= shopping_price data j <= 10000).
    { intros j Hj.
      unfold shopping_price.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) j) by lia.
      pose proof (PreH11 j ltac:(lia)) as [[[[[[[Hlower Hupper] _] _] _] _] _] _].
      lia. }
    assert (Htriple : forall a b c, 0 <= a < b -> b < c < item_count ->
                       shopping_parent data a = shopping_parent data b ->
                       shopping_parent data b = shopping_parent data c ->
                       shopping_parent data a = 0).
    { intros a b c Hab Hbc.
      unfold shopping_parent.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) a) by lia.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) b) by lia.
      rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) c) by lia.
      intros Heq1 Heq2. apply (PreH12 a b c). intuition lia. }
    assert (Hrow := attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) attachment ltac:(lia)).
    assert (Hmatch : shopping_parent data attachment = item + 1).
    { unfold shopping_parent. rewrite <- Hrow. lia. }
    pose proof (shopping_attachment_update__attachment_scan
      data item_count item attachment first_cost first_value second_cost second_value
      Htriple Hprice ltac:(lia) ltac:(lia) PreH33) as Hnext.
    assert (Hmatched : Z.eqb (shopping_parent data attachment) (item + 1) = true).
    { apply Z.eqb_eq. exact Hmatch. }
    rewrite Hmatched in Hnext.
    assert (Hsentinel : Z.eqb first_cost 3201 = false).
    { apply Z.eqb_neq. lia. }
    rewrite Hsentinel in Hnext.
    unfold shopping_value, shopping_price in Hnext.
    rewrite <- Hrow in Hnext.
    rewrite <- Z.quot_div_nonneg in Hnext by lia.
    exact Hnext.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_5_3_split_goal_1 : maximize_shopping_value_entail_wit_5_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ShoppingAttachments.
  rewrite shopping_attachments_snoc__attachment_scan by lia.
  assert (Hmiss : shopping_parent data attachment <> item + 1).
  { unfold shopping_parent.
    destruct (Z_lt_ge_dec attachment (Zlength data)) as [Hinside|Houtside].
    - rewrite <- (attachment_row_default__attachment_scan data (@inhabitant (list Z) ltac:(assumption)) attachment) by lia.
      exact PreH1.
    - assert (Hrow : Znth attachment data nil = nil).
      { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Houtside. lia. }
      rewrite Hrow. change (0 <> item + 1). lia. }
  assert (Hmissed : Z.eqb (shopping_parent data attachment) (item + 1) = false).
  { apply Z.eqb_neq. exact Hmiss. }
  rewrite Hmissed, app_nil_r. exact PreH32.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_5_3 : maximize_shopping_value_entail_wit_5_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_5_3_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_1 : maximize_shopping_value_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH33. lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_2 : maximize_shopping_value_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH6. unfold ShoppingTable in *. intros r money Hr Hmoney Hdone. apply PreH32; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_3 : maximize_shopping_value_entail_wit_6_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace item_count with attachment by lia. exact PreH31.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_1 : maximize_shopping_value_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_1_split_goal_3.


Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_1 : maximize_shopping_value_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  apply PreH15; intuition lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_2 : maximize_shopping_value_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  rewrite <- PreH7.
  unfold ShoppingTable in PreH14 |- *.
  intros r money Hr Hmoney Hdone.
  apply PreH14; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_3 : maximize_shopping_value_entail_wit_6_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  specialize (PreH10 item ltac:(lia)).
  destruct PreH10 as [[[[[[[Hprice Hprice_max] _] _] _] _] _] _].
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_4 : maximize_shopping_value_entail_wit_6_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  specialize (PreH10 item ltac:(lia)).
  destruct PreH10 as [[[[[[[Hprice _] _] _] _] _] _] _].
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_6_2 : maximize_shopping_value_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_2.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_3.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_6_2_split_goal_4.


Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_9_split_goal_1 : maximize_shopping_value_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  unfold ShoppingGroupMaximum, MaxMin.max_value_of_subset_with_default.
  right. split.
  - intros code [[Hlow Hhigh] _]. lia.
  - reflexivity.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_9_split_goal_2 : maximize_shopping_value_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  specialize (PreH33 item money ltac:(intuition lia)) as [_ Hbound].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_9_split_goal_3 : maximize_shopping_value_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  specialize (PreH33 item money ltac:(intuition lia)) as [Hbound _].
  exact Hbound.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_9 : maximize_shopping_value_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_9_split_goal_3.



Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_1_split_goal_1 : maximize_shopping_value_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (option_2 = 2) by lia; subst option_2.
  assert (Hcost : shopping_option_cost 2 main_cost first_cost second_cost =
    main_cost + second_cost) by (change (main_cost + 0 + second_cost = main_cost + second_cost); lia).
  assert (Hvalue : shopping_option_value 2 main_value first_value second_value =
    main_value + second_value) by (change (main_value + 0 + second_value = main_value + second_value); lia).
  pose proof (shopping_take_improving__take_candidate
      (Znth item table (@inhabitant (list Z) ltac:(assumption))) money 2
      main_cost main_value first_cost first_value second_cost second_value best
      ltac:(lia) ltac:(rewrite Hcost; lia) ltac:(rewrite Hcost, Hvalue; lia)
      PreH41) as Hnew.
  rewrite Hcost, Hvalue in Hnew.
  exact Hnew.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_1_split_goal_2 : maximize_shopping_value_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH43 item (money - (main_cost + second_cost))
    ltac:(repeat split; try lia; left; lia)) as [_ Hcell].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_1 : maximize_shopping_value_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_1_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_2_split_goal_1 : maximize_shopping_value_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (option_2 = 3) by lia; subst option_2.
  assert (Hcost : shopping_option_cost 3 main_cost first_cost second_cost =
    main_cost + first_cost + second_cost) by (change (main_cost + first_cost + second_cost = main_cost + first_cost + second_cost); lia).
  assert (Hvalue : shopping_option_value 3 main_value first_value second_value =
    main_value + first_value + second_value) by (change (main_value + first_value + second_value = main_value + first_value + second_value); lia).
  pose proof (shopping_take_improving__take_candidate
      (Znth item table (@inhabitant (list Z) _)) money 3
      main_cost main_value first_cost first_value second_cost second_value best
      ltac:(lia) ltac:(rewrite Hcost; lia) ltac:(rewrite Hcost, Hvalue; lia)
      PreH42) as Hnew.
  rewrite Hcost, Hvalue in Hnew.
  exact Hnew.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_2_split_goal_2 : maximize_shopping_value_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH44 item (money - (main_cost + first_cost + second_cost))
    ltac:(repeat split; try lia; left; lia)) as [_ Hcell].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_2 : maximize_shopping_value_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_2_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_3_split_goal_1 : maximize_shopping_value_entail_wit_10_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (option_2 = 1) by lia; subst option_2.
  assert (Hcost : shopping_option_cost 1 main_cost first_cost second_cost =
    main_cost + first_cost) by (change (main_cost + first_cost + 0 = main_cost + first_cost); lia).
  assert (Hvalue : shopping_option_value 1 main_value first_value second_value =
    main_value + first_value) by (change (main_value + first_value + 0 = main_value + first_value); lia).
  pose proof (shopping_take_improving__take_candidate
      (Znth item table (@inhabitant (list Z) _)) money 1
      main_cost main_value first_cost first_value second_cost second_value best
      ltac:(lia) ltac:(rewrite Hcost; lia) ltac:(rewrite Hcost, Hvalue; lia)
      PreH41) as Hnew.
  rewrite Hcost, Hvalue in Hnew.
  exact Hnew.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_3_split_goal_2 : maximize_shopping_value_entail_wit_10_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH43 item (money - (main_cost + first_cost))
    ltac:(repeat split; try lia; left; lia)) as [_ Hcell].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_3 : maximize_shopping_value_entail_wit_10_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_3_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_3_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_4_split_goal_1 : maximize_shopping_value_entail_wit_10_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (option_2 = 0) by lia; subst option_2.
  assert (Hcost : shopping_option_cost 0 main_cost first_cost second_cost =
    main_cost) by (change (main_cost + 0 + 0 = main_cost); lia).
  assert (Hvalue : shopping_option_value 0 main_value first_value second_value =
    main_value) by (change (main_value + 0 + 0 = main_value); lia).
  pose proof (shopping_take_improving__take_candidate
      (Znth item table (@inhabitant (list Z) _)) money 0
      main_cost main_value first_cost first_value second_cost second_value best
      ltac:(lia) ltac:(rewrite Hcost; lia) ltac:(rewrite Hcost, Hvalue; lia)
      PreH42) as Hnew.
  rewrite Hcost, Hvalue in Hnew.
  exact Hnew.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_4_split_goal_2 : maximize_shopping_value_entail_wit_10_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH44 item (money - main_cost)
    ltac:(repeat split; try lia; left; lia)) as [_ Hcell].
  lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_4 : maximize_shopping_value_entail_wit_10_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_4_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_10_4_split_goal_2.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_5_split_goal_1 : maximize_shopping_value_entail_wit_10_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (assert (option_2 = 2) by lia; subst option_2).
  apply retain_shopping_maximum__keep_candidate.
  - assumption.
  - unfold shopping_option_value, shopping_option_cost.
    cbn [Z.eqb orb].
    repeat rewrite Z.add_0_r.
    exact PreH1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_5 : maximize_shopping_value_entail_wit_10_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_5_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_6_split_goal_1 : maximize_shopping_value_entail_wit_10_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (assert (option_2 = 3) by lia; subst option_2).
  apply retain_shopping_maximum__keep_candidate.
  - assumption.
  - unfold shopping_option_value, shopping_option_cost.
    cbn [Z.eqb orb].
    repeat rewrite Z.add_0_r.
    exact PreH1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_6 : maximize_shopping_value_entail_wit_10_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_6_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_7_split_goal_1 : maximize_shopping_value_entail_wit_10_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (assert (option_2 = 1) by lia; subst option_2).
  apply retain_shopping_maximum__keep_candidate.
  - assumption.
  - unfold shopping_option_value, shopping_option_cost.
    cbn [Z.eqb orb].
    repeat rewrite Z.add_0_r.
    exact PreH1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_7 : maximize_shopping_value_entail_wit_10_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_7_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_8_split_goal_1 : maximize_shopping_value_entail_wit_10_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (assert (option_2 = 0) by lia; subst option_2).
  apply retain_shopping_maximum__keep_candidate.
  - assumption.
  - unfold shopping_option_value, shopping_option_cost.
    cbn [Z.eqb orb].
    repeat rewrite Z.add_0_r.
    exact PreH1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_8 : maximize_shopping_value_entail_wit_10_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_8_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_9_split_goal_1 : maximize_shopping_value_entail_wit_10_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst option_2.
  eapply (shopping_skip_unaffordable__skip_candidate _ _ 2%Z).
  - eassumption.
  - change (money < main_cost + 0 + second_cost)%Z.
    repeat rewrite Z.add_0_r.
    exact (Z.gt_lt _ _ PreH1).
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_9 : maximize_shopping_value_entail_wit_10_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_9_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_10_split_goal_1 : maximize_shopping_value_entail_wit_10_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst option_2.
  eapply (shopping_skip_unaffordable__skip_candidate _ _ 3%Z).
  - eassumption.
  - change (money < main_cost + first_cost + second_cost)%Z.
    repeat rewrite Z.add_0_r.
    exact (Z.gt_lt _ _ PreH1).
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_10 : maximize_shopping_value_entail_wit_10_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_10_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_11_split_goal_1 : maximize_shopping_value_entail_wit_10_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst option_2.
  eapply (shopping_skip_unaffordable__skip_candidate _ _ 1%Z).
  - eassumption.
  - change (money < main_cost + first_cost + 0)%Z.
    repeat rewrite Z.add_0_r.
    exact (Z.gt_lt _ _ PreH1).
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_11 : maximize_shopping_value_entail_wit_10_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_11_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_12_split_goal_1 : maximize_shopping_value_entail_wit_10_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (option_2 = 0) by lia.
  subst option_2.
  eapply (shopping_skip_unaffordable__skip_candidate _ _ 0%Z).
  - eassumption.
  - change (money < main_cost + 0 + 0)%Z.
    repeat rewrite Z.add_0_r.
    exact (Z.gt_lt _ _ PreH1).
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_10_12 : maximize_shopping_value_entail_wit_10_12.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximize_shopping_value_entail_wit_10_12_split_goal_1.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_11_1 : maximize_shopping_value_entail_wit_11_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  set (updated := replace_Znth (item + 1)
    (replace_Znth money best (Znth (item + 1) table (@inhabitant (list Z) _))) table).
  prop_apply_p (IntArray2.full_Zlength items 60 3 data).
  Intros_p Hdata.
  prop_apply_p (IntArray2.full_Zlength dp 61 3201 updated).
  Intros_p Hupdated.
  assert (Htable : Zlength table = 61)
    by (unfold updated in Hupdated; rewrite Zlength_replace_Znth in Hupdated; exact Hupdated).
  assert (Hrow : 0 <= item + 1 < 61) by lia.
  sep_apply (IntArray2.full_split_to_missing_i dp (item + 1) 61 3201 updated Hrow).
  prop_apply_p (IntArray2.ElemArray.full_Zlength
    (IntArray2.row_addr dp 3201 (item + 1)) 3201 (Znth (item + 1) updated nil)).
  Intros_p Hwidth.
  sep_apply (IntArray2.missing_i_merge_to_full dp (item + 1) 61 3201
    updated (Znth (item + 1) updated nil) Hrow).
  rewrite replace_Znth_Znth.
  unfold updated in Hwidth.
  rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hwidth by lia.
  assert (Hcell : forall r m, 0 <= r <= item + 1 -> 0 <= m <= capacity ->
    Znth m (Znth r updated (@inhabitant (list Z) _)) 0 =
    if andb (Z.eqb r (item + 1)) (Z.eqb m money) then best
    else Znth m (Znth r table (@inhabitant (list Z) _)) 0).
  { intros r m Hr Hm. unfold updated.
    apply shopping_updated_cell__row_main; lia. }
  assert (HdefaultData : forall j, 0 <= j < item_count ->
    Znth j data (@inhabitant (list Z) _) = Znth j data nil).
  { intros. apply Znth_indep. lia. }
  assert (HdefaultOld : forall r, 0 <= r <= item + 1 ->
    Znth r table (@inhabitant (list Z) _) = Znth r table nil).
  { intros. apply Znth_indep. lia. }
  assert (HdefaultNew : forall r, 0 <= r <= item + 1 ->
    Znth r updated (@inhabitant (list Z) _) = Znth r updated nil).
  { intros. apply Znth_indep. lia. }
  assert (Hparent : shopping_parent data item = 0).
  { unfold shopping_parent. rewrite <- HdefaultData by lia. exact PreH34. }
  assert (Hprice : forall j, 0 <= j < item_count ->
    0 <= shopping_price data j <= 10000 /\ shopping_price data j mod 10 = 0).
  { intros j Hj. specialize (PreH9 j Hj).
    unfold shopping_price. rewrite <- HdefaultData by lia.
    destruct PreH9 as [[[[[[[Hlo Hhi] Hmod] _] _] _] _] _].
    split; [lia |].
    rewrite <- Z.rem_mod_nonneg by lia. exact Hmod. }
  assert (Hroots : forall j, 0 <= j < item_count ->
    shopping_parent data (shopping_root data j) = 0).
  { assert (Hwell : forall j, 0 <= j < item_count ->
      0 <= shopping_parent data j <= item_count /\
      (shopping_parent data j = 0 \/
       shopping_parent data (shopping_parent data j - 1) = 0)).
    { intros x Hx. specialize (PreH9 x Hx).
      destruct PreH9 as [[[[[[[_ _] _] _] _] Hlo] Hhi] Hparents].
      unfold shopping_parent. rewrite <- (HdefaultData x Hx).
      split; [lia|].
      destruct (Z.eq_dec (Znth 2 (Znth x data (@inhabitant (list Z) _)) 0) 0) as [Hz|Hnz]; [auto|].
      right. rewrite <- HdefaultData by lia.
      destruct Hparents; [contradiction|assumption]. }
    intros j Hj.
    exact (proj2 (shopping_root_main__row_main data item_count Hwell j Hj)). }
  assert (Hslots : (length (shopping_attachments data item item_count) <= 2)%nat).
  { eapply (shopping_prefix_shape__row_main data item_count); try lia.
    intros a b c Ha Hb Hab Hbc.
    unfold shopping_parent in *.
    rewrite <- (HdefaultData a), <- (HdefaultData b), <- (HdefaultData c) in *
      by lia.
    apply (PreH10 a b c). repeat split; auto; lia. }
  assert (Hbest : ShoppingMaximum data item_count (item + 1) (money * 10) best).
  { eapply (shopping_group_is_optimal__row_main data item_count item
      (Znth item table nil) money main_cost main_value first_cost first_value
      second_cost second_value best).
    - lia.
    - lia.
    - intros j Hj. specialize (Hprice j Hj). tauto.
    - exact Hroots.
    - exact Hslots.
    - exact Hparent.
    - unfold shopping_price. rewrite <- HdefaultData by lia.
      rewrite Z.quot_div_nonneg in PreH19 by (specialize (Hprice item ltac:(lia)); unfold shopping_price in Hprice; rewrite <- HdefaultData in Hprice by lia; lia).
      exact PreH19.
    - unfold shopping_value, shopping_price. rewrite <- HdefaultData by lia. exact PreH22.
    - exact PreH35.
    - intros m Hm. apply PreH37; lia.
    - replace 4 with option_2 by lia. rewrite <- HdefaultOld by lia. exact PreH36. }
  Exists updated.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold ShoppingTable in *.
      intros r m Hr Hm Hcovered.
      rewrite <- HdefaultNew by lia. rewrite Hcell by lia.
      destruct (Z.eq_dec r (item + 1)) as [->|Hne].
      * rewrite Z.eqb_refl. cbn [andb].
        destruct (Z.eq_dec m money) as [->|Hne].
        -- rewrite Z.eqb_refl. exact Hbest.
        -- pose proof (proj2 (Z.eqb_neq _ _) Hne) as E.
           rewrite E, HdefaultOld by lia. apply PreH37; lia.
      * pose proof (proj2 (Z.eqb_neq _ _) Hne) as E.
        rewrite E. cbn [andb].
        rewrite HdefaultOld by lia. apply PreH37; lia.
    + intros r m H.
      rewrite Hcell by lia.
      destruct (Z.eq_dec r (item + 1)) as [->|Hne].
      * rewrite Z.eqb_refl. cbn [andb].
        destruct (Z.eq_dec m money) as [->|Hne].
        -- rewrite Z.eqb_refl. lia.
        -- pose proof (proj2 (Z.eqb_neq _ _) Hne) as E.
           rewrite E. apply PreH38; lia.
      * pose proof (proj2 (Z.eqb_neq _ _) Hne) as E.
        rewrite E. cbn [andb]. apply PreH38; lia.

Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_11_2 : maximize_shopping_value_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength items 60 3 data).
  Intros_p Hdata.
  set (updated := replace_Znth (item + 1)
    (replace_Znth money (Znth money (Znth item table (@inhabitant (list Z) _)) 0)
      (Znth (item + 1) table (@inhabitant (list Z) _))) table).
  prop_apply_p (IntArray2.full_Zlength dp 61 3201 updated).
  Intros_p Hupdated.
  assert (Htable : Zlength table = 61).
  { unfold updated in Hupdated. now rewrite Zlength_replace_Znth in Hupdated. }
  assert (Hshape : IntArray2.full dp 61 3201 updated |--
      “ forall r, 0 <= r < 61 -> Zlength (Znth r updated nil) = 3201 ”).
  {
    unfold derivable1, coq_prop.
    intros state Hfull r Hr.
    pose proof (derivable1_imp _ _ state
      (IntArray2.full_split_to_missing_i dp r 61 3201 updated Hr) Hfull) as Hsplit.
    unfold sepcon in Hsplit.
    destruct Hsplit as (row_state & rest_state & Hjoin & Hrow & Hrest).
    exact (derivable1_imp _ _ row_state
      (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr dp 3201 r)
        3201 (Znth r updated nil)) Hrow).
  }
  prop_apply_p Hshape.
  Intros_p Hrows.
  assert (Hvalue : Znth money (Znth item table (@inhabitant (list Z) _)) 0 =
                  Znth money (Znth item table nil) 0).
  { rewrite (Znth_indep table item (@inhabitant (list Z) _) nil) by lia. reflexivity. }
  assert (Hupdate : updated =
    replace_Znth (item + 1)
      (replace_Znth money (Znth money (Znth item table nil) 0)
        (Znth (item + 1) table nil)) table).
  {
    unfold updated. rewrite Hvalue.
    rewrite (Znth_indep table (item + 1) (@inhabitant (list Z) _) nil) by lia.
    reflexivity.
  }
  assert (Hrow : forall r, 0 <= r < 61 -> Zlength (Znth r table nil) = 3201).
  {
    intros r Hr. specialize (Hrows r Hr). rewrite Hupdate in Hrows.
    destruct (Z.eq_dec r (item + 1)) as [-> | Hneq].
    - rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hrows by lia. exact Hrows.
    - rewrite Znth_replace_Znth_Diff in Hrows by lia. exact Hrows.
  }
  assert (Hcell : forall r m, 0 <= r <= item + 1 -> 0 <= m <= capacity ->
    Znth m (Znth r updated nil) 0 =
      if Z.eq_dec r (item + 1) then
        if Z.eq_dec m money then Znth money (Znth item table nil) 0
        else Znth m (Znth r table nil) 0
      else Znth m (Znth r table nil) 0).
  {
    intros r m Hr Hm. rewrite Hupdate.
    assert (Hbounds : 0 <= r < 61) by lia.
    destruct (Z.eq_dec r (item + 1)) as [-> | Hneq].
    - rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec m money) as [-> | Hneq].
      + rewrite Znth_replace_Znth_Same by (rewrite Hrow; lia). reflexivity.
      + rewrite Znth_replace_Znth_Diff by (try rewrite Hrow; lia). reflexivity.
    - rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  }
  assert (Hparent : shopping_parent data item <> 0).
  {
    unfold shopping_parent.
    rewrite (Znth_indep data item nil (@inhabitant (list Z) _)) by lia.
    exact PreH30.
  }
  assert (Hmain : forall j, 0 <= j < item_count ->
    shopping_parent data j = 0 \/
    shopping_parent data (shopping_parent data j - 1) = 0).
  {
    intros j Hj. specialize (PreH9 j Hj).
    unfold shopping_parent.
    rewrite (Znth_indep data j (@inhabitant (list Z) _) nil) in PreH9 by lia.
    destruct PreH9 as (Hb & Hcases).
    destruct (Z.eq_dec (Znth 2 (Znth j data nil) 0) 0) as [Hz | Hnz].
    { now left. }
    right. destruct Hcases as [Hz | Hp]; [contradiction |].
    rewrite (Znth_indep data (Znth 2 (Znth j data nil) 0 - 1)
      (@inhabitant (list Z) _) nil) in Hp by lia.
    exact Hp.
  }
  Exists updated.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros r m Hr Hm Hprefix. rewrite Hcell by lia.
      destruct (Z.eq_dec r (item + 1)) as [-> | Hneq].
      * destruct (Z.eq_dec m money) as [-> | Hneq].
        -- apply shopping_skip_attachment__write_and_return; try assumption.
           apply PreH31; lia.
        -- apply PreH31; lia.
      * apply PreH31; lia.
    + intros r m ((((Hr & Hr') & Hm) & Hm') & Hprefix).
      rewrite (Znth_indep updated r (@inhabitant (list Z) _) nil) by lia.
      rewrite Hcell by lia.
      destruct (Z.eq_dec r (item + 1)) as [-> | Hneq].
      * destruct (Z.eq_dec m money) as [-> | Hneq].
        -- rewrite <- Hvalue.
           specialize (PreH32 item money ltac:(lia)). lia.
        -- rewrite (Znth_indep table (item + 1) nil (@inhabitant (list Z) _)) by lia.
           apply PreH32; lia.
      * rewrite (Znth_indep table r nil (@inhabitant (list Z) _)) by lia.
        apply PreH32; lia.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_1_split_goal_1 : maximize_shopping_value_entail_wit_12_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  assert (Hmoney : money = capacity + 1) by lia.
  subst money. apply PreH32; assumption.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_1_split_goal_2 : maximize_shopping_value_entail_wit_12_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  assert (Hmoney : money = capacity + 1) by lia.
  rewrite <- PreH6, <- Hmoney.
  assumption.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_1 : maximize_shopping_value_entail_wit_12_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_12_1_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_12_1_split_goal_2.


Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_2_split_goal_1 : maximize_shopping_value_entail_wit_12_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  assert (Hmoney : money = capacity + 1) by lia.
  subst money. apply PreH33; assumption.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_2_split_goal_2 : maximize_shopping_value_entail_wit_12_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption || lia).
  assert (Hmoney : money = capacity + 1) by lia.
  rewrite <- PreH6, <- Hmoney.
  assumption.
Qed.

Lemma proof_of_maximize_shopping_value_entail_wit_12_2 : maximize_shopping_value_entail_wit_12_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_12_2_split_goal_1.
  - Goal_apply proof_of_maximize_shopping_value_entail_wit_12_2_split_goal_2.


Qed.

Lemma proof_of_maximize_shopping_value_return_wit_1 : maximize_shopping_value_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength dp 61 3201 table).
  Intros_p Htable.
  prop_apply_p (IntArray2.full_Zlength items 60 3 data).
  Intros_p Hdata.
  Exists table.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite (Znth_indep table item_count (@inhabitant (list Z) _) nil) by lia.
    apply shopping_raw_budget__write_and_return; [lia | |].
    + intros j Hj. specialize (PreH9 j Hj).
      unfold shopping_price.
      destruct PreH9 as ((((((Hprice & Hrem) & _) & _) & _) & _) & _).
      rewrite Z.rem_mod_nonneg in Hrem by lia.
      rewrite (Znth_indep data j nil (@inhabitant (list Z) _)) by lia.
      tauto.
    + rewrite <- PreH6.
      replace (10 * capacity) with (capacity * 10) by lia.
      assert (item = item_count) by lia. subst item.
      apply PreH13; lia.
Qed.
