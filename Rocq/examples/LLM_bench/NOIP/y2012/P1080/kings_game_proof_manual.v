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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1080 Require Import kings_game_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1080 Require Import kings_game_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1080.kings_game_lib.
Local Open Scope sac.

Lemma proof_of_sort_ministers_safety_wit_4_split_goal_1 : sort_ministers_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in PreH16.
  pose proof (PreH16 pick ltac:(lia)) as Hbounds.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_sort_ministers_safety_wit_4_split_goal_2 : sort_ministers_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in PreH16.
  pose proof (PreH16 pick ltac:(lia)) as Hbounds.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_sort_ministers_safety_wit_4 : sort_ministers_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_sort_ministers_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_sort_ministers_safety_wit_5_split_goal_1 : sort_ministers_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in PreH16.
  pose proof (PreH16 j ltac:(lia)) as Hbounds.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_sort_ministers_safety_wit_5_split_goal_2 : sort_ministers_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in PreH16.
  pose proof (PreH16 j ltac:(lia)) as Hbounds.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_sort_ministers_safety_wit_5 : sort_ministers_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_sort_ministers_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_sort_ministers_entail_wit_1_split_goal_1 : sort_ministers_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_sort_ministers_entail_wit_1_split_goal_2 : sort_ministers_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: change True; exact I.
Qed.

Lemma proof_of_sort_ministers_entail_wit_1_split_goal_3 : sort_ministers_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterPermutation. repeat split; try lia; apply Permutation_refl.
Qed.

Lemma proof_of_sort_ministers_entail_wit_1 : sort_ministers_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_ministers_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sort_ministers_entail_wit_2_split_goal_1 : sort_ministers_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: assert (k=i) by lia; subst k; lia.
Qed.

Lemma proof_of_sort_ministers_entail_wit_2 : sort_ministers_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_sort_ministers_entail_wit_4_split_goal_1 : sort_ministers_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  intros k Hk.
  pose proof (minister_lengths__sort_swap left0 right0 l r n PreH12 PreH10) as [HL HR].
  rewrite !swap_lookup__sort_swap by lia.
  repeat match goal with |- context [if Z.eq_dec ?a ?b then _ else _] => destruct (Z.eq_dec a b); subst end;
  apply PreH16; lia.
Qed.

Lemma proof_of_sort_ministers_entail_wit_4_split_goal_2 : sort_ministers_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (minister_lengths__sort_swap left0 right0 l r n PreH12 PreH10) as [HL HR].
  rewrite !swap_lookup__sort_swap by lia.
  repeat match goal with |- context [if Z.eq_dec ?a ?b then _ else _] => destruct (Z.eq_dec a b); subst end;
  try (assert (pick = i) by lia; subst pick);
  first [apply PreH14; lia | apply PreH15; lia | lia].
Qed.

Lemma proof_of_sort_ministers_entail_wit_4_split_goal_3 : sort_ministers_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (minister_lengths__sort_swap left0 right0 l r n PreH12 PreH10) as [HL HR].
  apply increasing_prefix_extend__sort_swap.
  - rewrite hand_products_length__sort_swap by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !Zlength_replace_Znth. lia.
  - erewrite prefix_equal__sort_swap with (r:=hand_products l r).
    + exact PreH13.
    + lia.
    + rewrite hand_products_length__sort_swap by (rewrite ?Zlength_replace_Znth; lia).
      rewrite !Zlength_replace_Znth. lia.
    + rewrite hand_products_length__sort_swap by lia. lia.
    + intros k HK. repeat rewrite hand_products_lookup__sort_swap by (rewrite ?Zlength_replace_Znth; lia).
      rewrite !swap_lookup__sort_swap by lia.
      repeat match goal with |- context [if Z.eq_dec ?a ?b then _ else _] => destruct (Z.eq_dec a b); subst end; try lia; reflexivity.
  - intros k HK. repeat rewrite hand_products_lookup__sort_swap by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !swap_lookup__sort_swap by lia.
    repeat match goal with |- context [if Z.eq_dec ?a ?b then _ else _] => destruct (Z.eq_dec a b); subst end;
    try (assert (pick = i) by lia; subst pick);
    first [apply PreH14; lia | lia].
Qed.

Lemma proof_of_sort_ministers_entail_wit_4_split_goal_4 : sort_ministers_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (minister_lengths__sort_swap left0 right0 l r n PreH12 PreH10) as [HL HR].
  apply paired_swap_permutation__sort_swap; [exact PreH12 | lia | lia].
Qed.

Lemma proof_of_sort_ministers_entail_wit_4 : sort_ministers_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_sort_ministers_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_sort_ministers_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_sort_ministers_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_sort_ministers_return_wit_1_split_goal_1 : sort_ministers_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i=n) by lia.
  destruct (paired_lengths__sort_control left0 right0 l r n PreH6 PreH7 PreH8) as [Hl [Hr Hp]].
  rewrite Hi, <- Hp in PreH9.
  rewrite sublist_self in PreH9 by lia. exact PreH9.
Qed.

Lemma proof_of_sort_ministers_return_wit_1 : sort_ministers_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_ministers_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_big_multiply_safety_wit_3_split_goal_1 : big_multiply_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits output v i PreH12 ltac:(lia)) as Hd.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_big_multiply_safety_wit_3_split_goal_2 : big_multiply_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits output v i PreH12 ltac:(lia)) as Hd.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_big_multiply_safety_wit_3 : big_multiply_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_big_multiply_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_big_multiply_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_big_multiply_safety_wit_4_split_goal_1 : big_multiply_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits output v i PreH12 ltac:(lia)) as Hd.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_big_multiply_safety_wit_4_split_goal_2 : big_multiply_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits output v i PreH12 ltac:(lia)) as Hd.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_big_multiply_safety_wit_4 : big_multiply_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_big_multiply_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_big_multiply_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_big_multiply_entail_wit_1_split_goal_1 : big_multiply_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold sublist, decimal_value. simpl. ring.
Qed.

Lemma proof_of_big_multiply_entail_wit_1 : big_multiply_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_multiply_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_big_multiply_entail_wit_2 : big_multiply_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits output v i PreH12 ltac:(lia)) as Hd.
  assert (Hcurrent : 0 <= Znth i output 0 * factor + carry) by nia.
  pose proof (decimal_multiply_step__multiply_transition digits input output v factor carry i ltac:(lia) PreH4 ltac:(lia) PreH10 PreH12 PreH13 PreH14) as Hstep.
  cbv zeta in Hstep.
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.quot_div_nonneg by lia.
  Exists (replace_Znth i ((Znth i output 0 * factor + carry) mod 10) output).
  Exists (decimal_value (replace_Znth i ((Znth i output 0 * factor + carry) mod 10) output)).
  destruct Hstep as [Hcarry [Hrep [Hsuffix Hprefix]]].
  split_pure_spatial.
  - cancel (IntArray.full value digits (replace_Znth i ((Znth i output 0 * factor + carry) mod 10) output)).
  - split_pures; dump_pre_spatial; tauto || lia.
Qed.

Lemma proof_of_big_multiply_return_wit_1_split_goal_1 : big_multiply_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = digits) by lia. subst i.
  destruct PreH10 as [Hilen [Hidigits Hiv]].
  destruct PreH12 as [Holen [Hodigits Hov]].
  rewrite (sublist_self input digits ltac:(lia)) in PreH14.
  rewrite (sublist_self output digits ltac:(lia)) in PreH14.
  pose proof (decimal_value_nonnegative__multiply_transition output Hodigits) as Hnonneg.
  assert (Hpow : 0 < 10 ^ digits) by (apply Z.pow_pos_nonneg; lia).
  assert (Hcarry : carry = 0) by nia.
  unfold DecimalRep. repeat split; try assumption. nia.
Qed.

Lemma proof_of_big_multiply_return_wit_1 : big_multiply_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_multiply_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_big_divide_safety_wit_5_split_goal_1 : big_divide_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits input (decimal_value input) i PreH10 ltac:(lia)).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_big_divide_safety_wit_5_split_goal_2 : big_divide_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (decimal_digit_bounds__decimal_safety digits input (decimal_value input) i PreH10 ltac:(lia)).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_big_divide_safety_wit_5 : big_divide_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_big_divide_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_big_divide_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_big_divide_entail_wit_1 : big_divide_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength quotient digits oldq).
  Intros_p Hlen.
  Exists (@nil Z) 0.
  replace (digits-1+1) with digits by lia.
  replace (digits-(digits-1)-1) with 0 by lia.
  rewrite (sublist_self oldq digits ltac:(lia)).
  rewrite (Zsublist_nil input digits digits) by lia.
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel (IntArray.full value digits input).
    sep_apply_l_atomic (IntArray.full_to_seg quotient digits oldq).
    cancel (IntArray.seg quotient 0 digits oldq).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: unfold DecimalRep, decimal_value; simpl; repeat split; try lia; constructor.
Qed.

Lemma proof_of_big_divide_entail_wit_2 : big_divide_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit: 0 <= Znth i input 0 <= 9).
  { destruct PreH10 as [Hl [Ha _]]. unfold BigInteger in Ha. rewrite Forall_forall in Ha. apply Ha.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hl. lia. }
  rewrite zdiv_equiv by nia.
  rewrite Z.rem_mod_nonneg by nia.
  set (digit := (remainder*10+Znth i input 0)/divisor).
  prop_apply_p (IntArray.full_Zlength quotient (i+1)
    (replace_Znth i digit (sublist 0 (i+1) oldq))).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  assert (Hold: i+1 <= Zlength oldq).
  { rewrite Zlength_sublist' in Hlen.
    pose proof (Nat.le_min_r (Z.to_nat (i+1)) (length oldq)).
    rewrite Zlength_correct. simpl in Hlen. lia. }
  assert (Hstep := decimal_divide_step__divide_transition digits input i divisor
    remainder high q PreH10 ltac:(lia) ltac:(lia) ltac:(lia) PreH11 PreH12).
  destruct Hstep as [Hrep Heq].
  replace (10*remainder+Znth i input 0) with (remainder*10+Znth i input 0) in * by ring.
  fold digit in Hrep, Heq.
  assert (Hmod: 0 <= (remainder*10+Znth i input 0) mod divisor < divisor)
    by (apply Z.mod_pos_bound; lia).
  Exists (digit::high) (digit+10*q).
  replace (i-1+1) with i by lia.
  replace (digits-(i-1)-1) with (digits-i) by lia.
  split_pure_spatial.
  - cancel (IntArray.full value digits input).
    rewrite (updated_prefix_split__divide_transition oldq i digit ltac:(lia) Hold).
    sep_apply_l_atomic (IntArray.full_split_to_seg quotient i (i+1)
      (sublist 0 i oldq ++ (digit::nil)) ltac:(lia)).
    assert (Hp: Zlength (sublist 0 i oldq)=i) by (rewrite Zlength_sublist; lia).
    rewrite (sublist_split_app_l 0 i (sublist 0 i oldq) (digit::nil)) by lia.
    rewrite (sublist_self (sublist 0 i oldq) i ltac:(lia)).
    rewrite (sublist_split_app_r i (i+1) i (sublist 0 i oldq) (digit::nil)) by lia.
    replace (i-i) with 0 by lia. replace (i+1-i) with 1 by lia.
    change (sublist 0 1 (digit::nil)) with (digit::nil).
    sep_apply_l_atomic (IntArray.seg_merge_to_seg quotient i (i+1) digits
      (digit::nil) high ltac:(lia)).
    change ((digit::nil) ++ high) with (digit::high).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (apply Z.mod_pos_bound; lia).
Qed.

Lemma proof_of_big_divide_return_wit_1 : big_divide_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi: i = -1) by lia. subst i.
  replace (-1+1) with 0 in * by lia.
  replace (digits - -1 - 1) with digits in * by lia.
  assert (Hlen: Zlength input=digits) by (destruct PreH10 as [? _]; assumption).
  rewrite (sublist_self input digits ltac:(lia)) in PreH12.
  assert (Hq: decimal_value input / divisor = q).
  { symmetry. apply Z.div_unique with (r:=remainder); [left; lia|lia]. }
  Exists high.
  rewrite zdiv_equiv by
    (try lia; destruct PreH10 as [_ [Ha _]];
      pose proof (decimal_value_nonnegative__multiply_transition input Ha); lia).
  rewrite Zsublist_nil by lia.
  rewrite IntArray.seg_empty.
  Intros_p Hempty.
  split_pure_spatial.
  - cancel (IntArray.full value digits input).
    unfold IntArray.full, IntArray.seg, indexed_full. cancel.
  - split_pures; dump_pre_spatial; try assumption.
    rewrite Hq. exact PreH11.
Qed.

Lemma proof_of_big_update_max_entail_wit_1_split_goal_1 : big_update_max_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (digits - 1 + 1) with digits by lia.
  repeat rewrite Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_big_update_max_entail_wit_1 : big_update_max_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_big_update_max_entail_wit_2_split_goal_1 : big_update_max_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i - 1 + 1) with i by lia.
  destruct PreH7 as [Hc _]. destruct PreH8 as [Hb _].
  rewrite (sublist_split i digits (i+1) c) by lia.
  rewrite (sublist_split i digits (i+1) b) by lia.
  rewrite (sublist_single 0 i c), (sublist_single 0 i b) by lia.
  rewrite PreH1, PreH9. reflexivity.
Qed.

Lemma proof_of_big_update_max_entail_wit_2 : big_update_max_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_big_update_max_entail_wit_3_split_goal_1 : big_update_max_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hb _].
  rewrite Zsublist_nil by lia. rewrite app_nil_l.
  rewrite (sublist_self b) by lia. reflexivity.
Qed.

Lemma proof_of_big_update_max_entail_wit_3 : big_update_max_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_big_update_max_entail_wit_4_split_goal_1 : big_update_max_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply copy_prefix_step__maximum_control; try lia.
  - exact (proj1 PreH8).
  - exact (proj1 PreH9).
Qed.

Lemma proof_of_big_update_max_entail_wit_4 : big_update_max_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_big_update_max_return_wit_1_split_goal_1 : big_update_max_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HlenC : Zlength c = digits) by (unfold DecimalRep in *; tauto).
  assert (HlenB : Zlength b = digits) by (unfold DecimalRep in *; tauto).
  assert (Hcb : decimal_value b < decimal_value c).
  { eapply (decimal_high_digit_compare__maximum_result digits b c i); eauto; lia. }
  rewrite Z.max_l by lia.
  replace j with digits by lia.
  rewrite sublist_self by lia.
  rewrite Zsublist_nil by lia.
  rewrite app_nil_r. assumption.
Qed.

Lemma proof_of_big_update_max_return_wit_1 : big_update_max_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_big_update_max_return_wit_2_split_goal_1 : big_update_max_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcb : decimal_value c < decimal_value b).
  { eapply (decimal_high_digit_compare__maximum_result digits c b i); eauto; lia. }
  rewrite Z.max_r by lia. assumption.
Qed.

Lemma proof_of_big_update_max_return_wit_2 : big_update_max_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_big_update_max_return_wit_3_split_goal_1 : big_update_max_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HlenC : Zlength c = digits) by (unfold DecimalRep in *; tauto).
  assert (HlenB : Zlength b = digits) by (unfold DecimalRep in *; tauto).
  assert (Hcb : c = b).
  { match goal with
    | H : sublist (i + 1) digits c = sublist (i + 1) digits b |- _ =>
      replace (i + 1) with 0 in H by lia;
      repeat rewrite sublist_self in H by lia; exact H
    end. }
  subst c. rewrite Z.max_id. assumption.
Qed.

Lemma proof_of_big_update_max_return_wit_3 : big_update_max_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_big_update_max_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_kings_game_entail_wit_1_split_goal_1 : kings_game_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DecimalRep, decimal_value. repeat split; try reflexivity. constructor.
Qed.

Lemma proof_of_kings_game_entail_wit_1_split_goal_2 : kings_game_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DecimalRep, decimal_value. repeat split; try reflexivity. constructor.
Qed.

Lemma proof_of_kings_game_entail_wit_1_split_goal_3 : kings_game_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DecimalRep, decimal_value. repeat split; try reflexivity. constructor.
Qed.

Lemma proof_of_kings_game_entail_wit_1 : kings_game_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kings_game_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_kings_game_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_kings_game_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_kings_game_entail_wit_2_split_goal_1 : kings_game_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply decimal_append_zero__game_initialization. exact PreH16.
Qed.

Lemma proof_of_kings_game_entail_wit_2_split_goal_2 : kings_game_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply decimal_append_zero__game_initialization. exact PreH15.
Qed.

Lemma proof_of_kings_game_entail_wit_2_split_goal_3 : kings_game_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply decimal_append_zero__game_initialization. exact PreH14.
Qed.

Lemma proof_of_kings_game_entail_wit_2 : kings_game_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kings_game_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_kings_game_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_kings_game_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_kings_game_entail_wit_3 : kings_game_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  assert (Hi : i = digits) by lia. subst i.
  rewrite !Z.quot_div_nonneg by lia.
  rewrite !Z.rem_mod_nonneg by (try lia; apply Z.div_pos; lia).
  Exists l r
    (replace_Znth 3 (king / 1000)
      (replace_Znth 2 ((king / 100) mod 10)
        (replace_Znth 1 ((king / 10) mod 10)
          (replace_Znth 0 (king mod 10) p)))) q b 0.
  sep_apply_l_atomic (IntArray.seg_to_full quotient 0 digits q).
  sep_apply_l_atomic (IntArray.seg_to_full best 0 digits b).
  replace (quotient + 0 * sizeof(INT)) with quotient by lia.
  replace (best + 0 * sizeof(INT)) with best by lia.
  replace (digits - 0) with digits by lia.
  split_pure_spatial.
  - cancel (IntArray.full left n l).
    cancel (IntArray.full right n r).
    cancel (IntArray.full product digits
        (replace_Znth 3 (king / 1000)
          (replace_Znth 2 ((king / 100) mod 10)
            (replace_Znth 1 ((king / 10) mod 10)
              (replace_Znth 0 (king mod 10) p))))).
    cancel (IntArray.full quotient digits q).
    cancel (IntArray.full best digits b).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold left_product. rewrite Zsublist_nil by lia. cbn [fold_right].
      rewrite Z.mul_1_r. apply king_encoding__game_initialization; try lia.
      exact PreH14.
    + unfold left_product. rewrite Zsublist_nil by lia. cbn [fold_right].
      rewrite Z.mul_1_r. change (king < 10000). lia.
    + unfold RewardMaximum, MaxMin.max_value_of_subset_with_default.
      right. split.
      * intros k Hk. change (0 <= k < 0) in Hk. lia.
      * reflexivity.
Qed.

Lemma proof_of_kings_game_entail_wit_4 : kings_game_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  pose proof (PreH20 i ltac:(lia)) as [[Hleft Hright] Hrightupper].
  assert (Hil : 0 <= i < Zlength l).
  { split; [lia|]. apply positive_Znth_range__game_transition; lia. }
  assert (Hir : 0 <= i < Zlength r).
  { split; [lia|]. apply positive_Znth_range__game_transition; lia. }
  destruct PreH21 as [Hplen [Hpdigits Hpvalue]].
  destruct PreH23 as [Hblen [Hbdigits Hbvalue]].
  destruct PreH7 as [Hqlen [Hqdigits Hqvalue]].
  pose proof (decimal_value_nonnegative__multiply_transition p Hpdigits) as Hpnonneg.
  rewrite Z.quot_div_nonneg in Hqvalue by lia.
  rewrite (Znth_indep r i 0 1 Hir) in Hqvalue.
  assert (Hreward : decimal_value output = MinisterReward king l r i).
  { unfold MinisterReward. rewrite <- Hpvalue. exact Hqvalue. }
  assert (Hprod : DecimalRep digits output_3 (king * left_product l (i+1))).
  { rewrite left_product_step__game_transition by exact Hil.
    replace (king * (left_product l i * Znth i l 0))
      with (decimal_value p * Znth i l 0) by (rewrite Hpvalue; ring).
    exact PreH2. }
  pose proof (prefix_growth__game_transition i n (king * left_product l i)
    (Znth i l 0) ltac:(lia) PreH22 Hleft) as [Hgrowth Hcapacity].
  assert (Hbound : king * left_product l (i+1) < 10^(4*(i+1+1))).
  { rewrite left_product_step__game_transition by exact Hil.
    replace (i+1+1) with (i+2) by lia. nia. }
  rewrite Hreward, Hbvalue in PreH5.
  pose proof (reward_maximum_step__game_transition king l r i answer
    PreH24 PreH14) as Hmaximum.
  Exists l r output_3 output output_2
    (Z.max (MinisterReward king l r i) answer).
  split_pure_spatial.
  - cancel (IntArray.full left n l).
    cancel (IntArray.full right n r).
    cancel (IntArray.full product digits output_3).
    cancel (IntArray.full quotient digits output).
    cancel (IntArray.full best digits output_2).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_kings_game_return_wit_1 : kings_game_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  assert (Hi : i = n) by lia. subst i.
  pose proof (paired_permutation_facts__final_result left0 right0 l r PreH11)
    as [Hpaired Hlength].
  rewrite PreH9 in Hlength.
  assert (Hfinal : KingsGameSpec king left0 right0 answer).
  { apply (sorted_paired_minimax__final_result king left0 right0 l r answer).
    - lia.
    - exact PreH11.
    - exact PreH12.
    - intros k Hk. rewrite Hlength in Hk.
      specialize (PreH13 k Hk). tauto.
    - rewrite PreH9. exact PreH17. }
  subst digits.
  Exists l r p q b answer.
  split_pure_spatial.
  - cancel (IntArray.full left n l).
    cancel (IntArray.full right n r).
    cancel (IntArray.full product (4 * (n + 1)) p).
    cancel (IntArray.full quotient (4 * (n + 1)) q).
    cancel (IntArray.full best (4 * (n + 1)) b).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_11_pure_split_goal_1 : kings_game_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hbds. lia.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_11_pure_split_goal_2 : kings_game_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hbds. lia.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_11_pure_split_goal_3 : kings_game_partial_solve_wit_11_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  rewrite <- PreH18. destruct PreH26 as [Hl [Hd Hv]].
  unfold DecimalRep. repeat split; auto.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_11_pure : kings_game_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kings_game_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_kings_game_partial_solve_wit_11_pure_split_goal_2.
  - Goal_apply proof_of_kings_game_partial_solve_wit_11_pure_split_goal_3.

Qed.

Lemma proof_of_kings_game_partial_solve_wit_12_pure_split_goal_1 : kings_game_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  rewrite <- PreH20. destruct PreH14 as [Hl [Hd Hv]].
  unfold DecimalRep. repeat split; auto.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_12_pure_split_goal_2 : kings_game_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  rewrite <- PreH20. destruct PreH30 as [Hl [Hd Hv]].
  unfold DecimalRep. repeat split; auto.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_12_pure : kings_game_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kings_game_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_kings_game_partial_solve_wit_12_pure_split_goal_2.

Qed.

Lemma proof_of_kings_game_partial_solve_wit_13_pure_split_goal_1 : kings_game_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  pose proof (PreH30 i ltac:(lia)) as Hbds. lia.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_13_pure_split_goal_2 : kings_game_partial_solve_wit_13_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  pose proof (PreH30 i ltac:(lia)) as Hbds. lia.
Qed.

Lemma proof_of_kings_game_partial_solve_wit_13_pure_split_goal_3 : kings_game_partial_solve_wit_13_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinisterHandsBounded in *.
  dump_pre_spatial.
  pose proof (PreH30 i ltac:(lia)) as [[Hleft Hright] Hrightupper].
  destruct PreH31 as [Hl [Hd Hv]]. rewrite Hv.
  exact (proj2 (prefix_growth__game_transition i n (king * left_product l i)
    (Znth i l 0) ltac:(lia) PreH32 Hleft)).
Qed.

Lemma proof_of_kings_game_partial_solve_wit_13_pure : kings_game_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_kings_game_partial_solve_wit_13_pure_split_goal_1.
  - Goal_apply proof_of_kings_game_partial_solve_wit_13_pure_split_goal_2.
  - Goal_apply proof_of_kings_game_partial_solve_wit_13_pure_split_goal_3.

Qed.

Lemma proof_of_sort_ministers_entail_wit_3_1_split_goal_1 : sort_ministers_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k j) as [Heq | Hneq].
  - subst k. lia.
  - pose proof (PreH16 k ltac:(lia)). lia.
Qed.

Lemma proof_of_sort_ministers_entail_wit_3_1 : sort_ministers_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_ministers_entail_wit_3_1_split_goal_1.
Qed.
