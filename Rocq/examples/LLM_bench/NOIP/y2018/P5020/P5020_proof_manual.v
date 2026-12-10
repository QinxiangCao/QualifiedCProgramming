From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020 Require Import P5020_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020 Require Import P5020_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib.
Local Open Scope sac.

Lemma proof_of_sort_coins_entail_wit_1_split_goal_1 : sort_coins_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct input; exact I.
Qed.

Lemma proof_of_sort_coins_entail_wit_1_split_goal_2 : sort_coins_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_coins_entail_wit_1 : sort_coins_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_coins_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_coins_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_1 : sort_coins_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_2 : sort_coins_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_3 : sort_coins_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_4 : sort_coins_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_5 : sort_coins_entail_wit_2_split_goal_5.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2_split_goal_6 : sort_coins_entail_wit_2_split_goal_6.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_2 : sort_coins_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n current).
  Intros_p Hlen.
  assert (Hi : 0 <= i < Zlength current) by lia.
  pose proof (proj1 (forall_znth__insertion_transitions _ current) PreH8 i Hi) as Hlo.
  pose proof (proj1 (forall_znth__insertion_transitions _ current) PreH9 i Hi) as Hhi.
  Exists current.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      first [ solve [rewrite replace_Znth_Znth; assumption]
            | solve [rewrite Zsublist_nil by lia; constructor]
            | solve [intros; lia] ].
Qed. 

Lemma proof_of_sort_coins_entail_wit_3_split_goal_1 : sort_coins_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_3_split_goal_2 : sort_coins_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_3_split_goal_3 : sort_coins_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_3_split_goal_4 : sort_coins_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_3_split_goal_5 : sort_coins_entail_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_sort_coins_entail_wit_3 : sort_coins_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  set (shifted := replace_Znth j (Znth (j - 1) current 0) current).
  prop_apply_p (IntArray.full_Zlength a n shifted).
  Intros_p Hlen.
  assert (Hcur : Zlength current = n).
  { unfold shifted in Hlen. rewrite Zlength_replace_Znth in Hlen. lia. }
  assert (Hright : forall p, j < p <= i -> x < Znth p current 0).
  { intros p Hp. apply PreH14. lia. }
  assert (Hcross : forall p q, 0 <= p < j -> j < q <= i ->
      Znth p current 0 <= Znth q current 0).
  { intros p q Hp Hq. apply PreH15. lia. }
  pose proof (move_hole_order__insertion_transitions current i j x
    ltac:(lia) ltac:(lia) ltac:(lia) PreH12 PreH13 Hright Hcross)
    as (Hleft & Hright' & Hguard' & Hcross').
  change (increasing (sublist 0 (j - 1) shifted)) in Hleft.
  change (increasing (sublist j (i + 1) shifted)) in Hright'.
  assert (Hperm : Permutation input (replace_Znth (j - 1) x shifted)).
  { eapply Permutation_trans; [exact PreH11|].
    unfold shifted.
    replace j with ((j - 1) + 1) at 1 3 by lia.
    apply filled_hole_swap__insertion_transitions; lia. }
  assert (Hidx : 0 <= j - 1 < Zlength current) by lia.
  pose proof (proj1 (forall_znth__insertion_transitions _ current) PreH16 _ Hidx) as Hcopylo.
  pose proof (proj1 (forall_znth__insertion_transitions _ current) PreH17 _ Hidx) as Hcopyhi.
  Exists shifted.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      first [ solve [replace (j - 1 + 1) with j by lia; exact Hright']
            | solve [intros p Hp; apply Hguard'; lia]
            | solve [intros p q Hpq; apply Hcross'; lia]
            | solve [unfold shifted; apply forall_replace__insertion_transitions; try assumption; lia] ].
Qed. 

Lemma proof_of_sort_coins_entail_wit_4_1_split_goal_1 : sort_coins_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply forall_replace__insertion_transitions; try assumption; lia.
Qed.

Lemma proof_of_sort_coins_entail_wit_4_1_split_goal_2 : sort_coins_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply forall_replace__insertion_transitions; try assumption; lia.
Qed.

Lemma proof_of_sort_coins_entail_wit_4_1_split_goal_3 : sort_coins_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply increasing_fill_hole__insertion_transitions; try assumption; try lia.
Qed.

Lemma proof_of_sort_coins_entail_wit_4_1 : sort_coins_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_coins_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_sort_coins_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_sort_coins_entail_wit_4_1_split_goal_3.
Qed. 

Lemma proof_of_sort_coins_entail_wit_4_2_split_goal_1 : sort_coins_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply forall_replace__insertion_transitions; try assumption; lia.
Qed.

Lemma proof_of_sort_coins_entail_wit_4_2_split_goal_2 : sort_coins_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply forall_replace__insertion_transitions; try assumption; lia.
Qed.

Lemma proof_of_sort_coins_entail_wit_4_2_split_goal_3 : sort_coins_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply increasing_fill_hole__insertion_transitions; try assumption; try lia.
  all: first [ solve [intros p Hp; apply PreH14; lia]
             | solve [intros p q Hp Hq; apply PreH15; lia]
             | solve [right; exact PreH1] ].
Qed.

Lemma proof_of_sort_coins_entail_wit_4_2 : sort_coins_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_coins_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_sort_coins_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_sort_coins_entail_wit_4_2_split_goal_3.
Qed. 

Lemma proof_of_sort_coins_return_wit_1_split_goal_1 : sort_coins_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_sort_coins_return_wit_1 : sort_coins_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n current).
  Intros_p Hlength.
  assert (Hwhole : sublist 0 i current = current) by
    (apply sublist_self; lia).
  rewrite Hwhole in PreH7.
  Exists current.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_P5020_entail_wit_1 : P5020_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n sorted).
  Intros_p Hlength.
  assert (Hlo : 1 <= Znth (n-1) sorted 0).
  { apply (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH3); lia. }
  assert (Hhi : Znth (n-1) sorted 0 <= 25000).
  { pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH4 (n-1) ltac:(lia)) as H; lia. }
  assert (Hshape : forall (k:nat) x lo,
    IntArray.seg_shape x lo (lo+Z.of_nat k) |-- EX l, IntArray.seg x lo (lo+Z.of_nat k) l).
  { induction k as [|k IH]; intros x lo.
    - simpl. rewrite Z.add_0_r, IntArray.seg_shape_empty.
      Exists (@nil Z). rewrite IntArray.seg_empty.
      apply _derivable1_andp_intros; [dump_pre_spatial; reflexivity | cancel].
    - rewrite IntArray.seg_shape_unfold by lia. Intros v.
      replace (lo+Z.of_nat(S k)) with ((lo+1)+Z.of_nat k) by lia.
      sep_apply_l_atomic (IH x (lo+1)). Intros tail.
      Exists (v::tail). rewrite IntArray.seg_unfold.
      cancel.
  }
  assert (Hfull : forall x count, 0 <= count ->
    IntArray.full_shape x count |-- EX l, IntArray.full x count l).
  { intros x count Hn.
    sep_apply_l_atomic (IntArray.full_shape_to_seg_shape x count).
    replace count with (0+Z.of_nat (Z.to_nat count)) at 1 by lia.
    sep_apply_l_atomic (Hshape (Z.to_nat count) x 0).
    rewrite Z2Nat.id by lia. rewrite Z.add_0_l.
    Intros l. sep_apply_l_atomic (IntArray.seg_to_full x 0 count l).
    Exists l. rewrite Z.mul_0_l, Z.add_0_r. replace (count-0) with count by lia. cancel.

  }
  sep_apply_l_atomic (Hfull work 25001 ltac:(lia)). Intros table.
  Exists sorted table.
  repeat apply _derivable1_andp_intros.
  all: try (dump_pre_spatial; (assumption || lia)).
  - dump_pre_spatial. rewrite Zsublist_nil by lia. constructor.
  - cancel.
Qed. 

Lemma proof_of_P5020_entail_wit_2_split_goal_1 : P5020_entail_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). apply zero_prefix_store__initialization; assumption. Qed.

Lemma proof_of_P5020_entail_wit_2 : P5020_entail_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_P5020_entail_wit_2_split_goal_1. Qed. 

Lemma proof_of_P5020_entail_wit_3 : P5020_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hs : s = limit+1) by lia. subst s.
  prop_apply_p (IntArray.full_Zlength work 25001 (replace_Znth 0 1 table)).
  Intros_p Hlength.
  assert (Hlen : Zlength table = 25001) by (rewrite Zlength_replace_Znth in Hlength; exact Hlength).
  pose proof (flags_initialized__initialization table (limit+1) ltac:(lia) ltac:(lia) PreH13) as [Hflags Hreach].
  Exists coins (sublist 0 (limit+1) (replace_Znth 0 1 table)).
  repeat apply _derivable1_andp_intros.
  all: try (dump_pre_spatial; (assumption || lia)).
  - dump_pre_spatial. rewrite Zsublist_nil by lia. apply minimum_empty__initialization.

    - sep_apply_l_atomic (IntArray.full_split_to_seg work (limit+1) 25001 (replace_Znth 0 1 table) ltac:(lia)).
    sep_apply_l_atomic (IntArray.seg_to_full work 0 (limit+1) (sublist 0 (limit+1) (replace_Znth 0 1 table))).
    rewrite Z.mul_0_l, Z.add_0_r.
    replace (limit+1-0) with (limit+1) by lia.
    sep_apply_l_atomic (IntArray.seg_to_seg_shape work (limit+1) 25001 (sublist (limit+1) 25001 (replace_Znth 0 1 table))).
    cancel.
Qed. 

Lemma proof_of_P5020_entail_wit_4_split_goal_1 : P5020_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Heq : ?limit = Znth (?n - 1) ?coins 0 |- _ =>
    assert (Hlast : n - 1 < Zlength coins) by
      (apply valid_last_coin__bounds_final_result; rewrite <- Heq; lia)
  end.
  match goal with
  | Heq : ?limit = Znth (?n - 1) ?coins 0 |- Znth ?i ?coins 0 <= ?limit =>
    rewrite Heq;
    unfold Znth;
    apply increasing_nth__bounds_final_result;
    [ assumption | rewrite Zlength_correct in Hlast; lia ]
  end.
Qed.

Lemma proof_of_P5020_entail_wit_4_split_goal_2 : P5020_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Heq : ?limit = Znth (?n - 1) ?coins 0 |- _ =>
    assert (Hlast : n - 1 < Zlength coins) by
      (apply valid_last_coin__bounds_final_result; rewrite <- Heq; lia)
  end.
  match goal with
  | Hpos : Forall (Z.le 1) ?coins |- 1 <= Znth ?i ?coins 0 =>
    apply Forall_forall with (x := Znth i coins 0) in Hpos;
    [ exact Hpos | unfold Znth; apply nth_In; rewrite Zlength_correct in Hlast; lia ]
  end.
Qed.

Lemma proof_of_P5020_entail_wit_4 : P5020_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P5020_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_P5020_entail_wit_4_split_goal_2.
Qed. 

Lemma proof_of_P5020_entail_wit_5_1_split_goal_1 : P5020_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply dp_begin_coin__minimum_extension; assumption || lia.
Qed.

Lemma proof_of_P5020_entail_wit_5_1_split_goal_2 : P5020_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hi : i < Zlength coins) by (eapply positive_index__minimum_extension; eauto; lia).
  rewrite (sublist_0_succ_app 0 coins i) by lia.
  rewrite <- PreH13.
  pose proof (prefix_positive_upper__minimum_extension coins i coin PreH8 PreH9 PreH11 PreH13 ltac:(lia)) as Hp.
  pose proof (minimum_positive_extension__minimum_extension (sublist 0 i coins) coin answer Hp ltac:(lia) PreH18) as [Hr Hn].
  destruct PreH19 as [Hb Hdp].
  apply Hn. intro Hreach.
  apply (proj2 (Hdp coin ltac:(lia))) in Hreach.
  contradiction.
Qed.

Lemma proof_of_P5020_entail_wit_5_1 : P5020_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P5020_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_P5020_entail_wit_5_1_split_goal_2.
Qed. 

Lemma proof_of_P5020_entail_wit_5_2_split_goal_1 : P5020_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply dp_begin_coin__minimum_extension; assumption || lia.
Qed.

Lemma proof_of_P5020_entail_wit_5_2_split_goal_2 : P5020_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hi : i < Zlength coins) by (eapply positive_index__minimum_extension; eauto; lia).
  rewrite (sublist_0_succ_app 0 coins i) by lia.
  rewrite <- PreH13.
  pose proof (prefix_positive_upper__minimum_extension coins i coin PreH8 PreH9 PreH11 PreH13 ltac:(lia)) as Hp.
  pose proof (minimum_positive_extension__minimum_extension (sublist 0 i coins) coin answer Hp ltac:(lia) PreH18) as [Hr Hn].
  destruct PreH19 as [Hb Hdp].
  apply Hr. apply (proj1 (Hdp coin ltac:(lia))). exact PreH1.
Qed.

Lemma proof_of_P5020_entail_wit_5_2 : P5020_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P5020_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_P5020_entail_wit_5_2_split_goal_2.
Qed. 

Lemma proof_of_P5020_entail_wit_6_1_split_goal_1 : P5020_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P5020_entail_wit_6_1 : P5020_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength work (limit+1) (replace_Znth s 1 table)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  Exists coins (replace_Znth s 1 table).
  split_pure_spatial.
  - cancel (IntArray.seg_shape work (limit+1) 25001).
    cancel (IntArray.full work (limit+1) (replace_Znth s 1 table)).
    cancel (IntArray.full a n coins).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply DpCoinInnerProgress_replace_current; eauto; lia.
Qed. 

Lemma proof_of_P5020_entail_wit_6_2_split_goal_1 : P5020_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply dp_skip_zero__dp_transitions; eauto; lia.
Qed.

Lemma proof_of_P5020_entail_wit_6_2 : P5020_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P5020_entail_wit_6_2_split_goal_1.
Qed. 

Lemma proof_of_P5020_entail_wit_7_split_goal_1 : P5020_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hi : 0 <= i < Zlength coins).
  { apply (last_positive_index__dp_transitions coins n i); lia. }
  rewrite (sublist_0_succ_app 0 coins i Hi).
  rewrite <- PreH13.
  eapply dp_finish__dp_transitions; eauto.
Qed.

Lemma proof_of_P5020_entail_wit_7 : P5020_entail_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P5020_entail_wit_7_split_goal_1.
Qed. 

Lemma proof_of_P5020_return_wit_1_split_goal_1 : P5020_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n coins).
  Intros_p Hlength.
  dump_pre_spatial.
  eapply minimum_permutation__bounds_final_result; [eassumption |].
  match goal with
  | Hmin : MinimumMoneyTypes (sublist 0 ?index coins) _ |- _ =>
    rewrite (sublist_self coins index ltac:(lia)) in Hmin;
    exact Hmin
  end.
Qed.

Lemma proof_of_P5020_return_wit_1_split_goal_spatial : P5020_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.full_to_full_shape a n coins).
  sep_apply_l_atomic (IntArray.full_to_full_shape work (limit + 1) table).
  sep_apply_l_atomic (IntArray.full_shape_to_seg_shape work (limit + 1)).
  sep_apply_l_atomic (IntArray.seg_shape_merge_to_full_shape
    work 0 (limit + 1) 25001 ltac:(lia)).
  replace (work + 0 * sizeof(INT)) with work by lia.
  replace (25001 - 0) with 25001 by lia.
  cancel.
Qed.

Lemma proof_of_P5020_return_wit_1 : P5020_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P5020_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_P5020_return_wit_1_split_goal_1.
Qed. 

