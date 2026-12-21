From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Import p14635_c_program p14635_goal.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Import p14635_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14635.p14635_lib.
Local Open Scope sac.

Lemma proof_of_sort_prices_safety_wit_3_split_goal_1 : sort_prices_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_safety_wit_3_split_goal_2 : sort_prices_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_safety_wit_3 : sort_prices_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_prices_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_sort_prices_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_1 : sort_prices_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MergePrefix.
  assert (Hempty : forall (values : list Z) (point : Z),
    sublist point point values = []) by
    (intros values point; unfold sublist; apply skipn_all2;
     rewrite length_firstn; apply Nat.le_min_l).
  rewrite (Hempty sorted_2 begin), (Hempty sorted_2
    (begin + (finish - begin) ÷ 2)), (Hempty buffer begin).
  simpl.
  split; [lia |].
  split; [apply Permutation_refl |].
  split; [exact I | constructor].
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_2 : sort_prices_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  lia.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_3 : sort_prices_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  lia.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_4 : sort_prices_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (Hqlt : (finish - begin) ÷ 2 < finish - begin) by
    (apply quot_lt_self__recursive_sort_entry; lia).
  assert (Hsorted2len : finish <= Zlength sorted_2) by
    (eapply perm_slice_extend_right__recursive_sort_entry with
      (l1 := sorted) (l2 := sorted_2)
      (lo := begin + (finish - begin) ÷ 2) (hi := finish);
     [lia | lia | lia | exact PreH2]).
  assert (HleftEq : sublist begin
      (begin + (finish - begin) ÷ 2) sorted_2 =
      sublist begin (begin + (finish - begin) ÷ 2) sorted) by
    (apply sublist_eq_Znth__recursive_sort_entry; try lia;
     intros index Hrange; apply PreH4;
     destruct Hrange as [HloIndex HhiIndex];
     split; [split; lia | left; lia]).
  rewrite HleftEq. exact PreH7.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_5 : sort_prices_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct H as [[Hnon Hlt] Houtside].
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (HoutsideSecond :
    index < begin + (finish - begin) ÷ 2 \/ finish <= index) by lia.
  assert (HoutsideFirst :
    index < begin \/ begin + (finish - begin) ÷ 2 <= index) by lia.
  assert (HeqSecond : Znth index sorted_2 0 = Znth index sorted 0) by
    (apply PreH4; split; [split; assumption | exact HoutsideSecond]).
  assert (HeqFirst : Znth index sorted 0 = Znth index original 0) by
    (apply PreH8; split; [split; assumption | exact HoutsideFirst]).
  transitivity (Znth index sorted 0); assumption.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_6 : sort_prices_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (Hqlt : (finish - begin) ÷ 2 < finish - begin) by
    (apply quot_lt_self__recursive_sort_entry; lia).
  eapply compose_recursive_permutation__recursive_sort_entry with
    (middle := begin + (finish - begin) ÷ 2);
    try exact PreH1; try exact PreH2; try exact PreH4; try exact PreH5;
    try exact PreH6; try exact PreH8; try exact PreH10; try exact PreH12; lia.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_7 : sort_prices_entail_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (Hqlt : (finish - begin) ÷ 2 < finish - begin) by
    (apply quot_lt_self__recursive_sort_entry; lia).
  assert (Hfull : Permutation (sublist begin finish original)
      (sublist begin finish sorted_2)) by
    (eapply compose_recursive_permutation__recursive_sort_entry with
      (middle := begin + (finish - begin) ÷ 2);
      try exact PreH1; try exact PreH2; try exact PreH4; try exact PreH5;
      try exact PreH6; try exact PreH8; try exact PreH10; try exact PreH12; lia).
  apply Forall_perm__recursive_sort_entry with
    (l1 := sublist begin finish original);
    [exact Hfull | exact PreH14].
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_8 : sort_prices_entail_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (Hqlt : (finish - begin) ÷ 2 < finish - begin) by
    (apply quot_lt_self__recursive_sort_entry; lia).
  assert (Hfull : Permutation (sublist begin finish original)
      (sublist begin finish sorted_2)) by
    (eapply compose_recursive_permutation__recursive_sort_entry with
      (middle := begin + (finish - begin) ÷ 2);
      try exact PreH1; try exact PreH2; try exact PreH4; try exact PreH5;
      try exact PreH6; try exact PreH8; try exact PreH10; try exact PreH12; lia).
  apply Forall_perm__recursive_sort_entry with
    (l1 := sublist begin finish original);
    [exact Hfull | exact PreH13].
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_9 : sort_prices_entail_wit_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : (finish - begin) ÷ 2 < finish - begin) by
    (apply quot_lt_self__recursive_sort_entry; lia).
  lia.
Qed.

Lemma proof_of_sort_prices_entail_wit_1_split_goal_10 : sort_prices_entail_wit_1_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : 1 <= (finish - begin) ÷ 2) by
    (apply quot_ge_one__recursive_sort_entry; lia).
  lia.
Qed.

Lemma proof_of_sort_prices_entail_wit_1 : sort_prices_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_6.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_7.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_8.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_9.
  - Goal_apply proof_of_sort_prices_entail_wit_1_split_goal_10.
Qed.

Lemma proof_of_sort_prices_entail_wit_2_1 : sort_prices_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength scratch 100000 (replace_Znth output (Znth right values 0) buffer)).
  Intros_p HbuflenWrite.
  assert (Hbuflen : Zlength buffer = 100000) by (rewrite Zlength_replace_Znth in HbuflenWrite; exact HbuflenWrite).
  prop_apply_p (IntArray.full_Zlength prices 100000 values).
  Intros_p Hvalueslen.
  Exists values (replace_Znth output (Znth right values 0) buffer).
  split_pure_spatial.
  - cancel (IntArray.full scratch 100000 (replace_Znth output (Znth right values 0) buffer)).
    cancel (IntArray.full prices 100000 values).
  - split_pures; [ dump_pre_spatial; solve [assumption | lia] .. | ].
    dump_pre_spatial.
    assert (HrightNonempty : right < finish) by lia.
    assert (HleftNil : sublist left middle values = nil) by
      (apply sublist_nil_by_range__merge_cursor_step; lia).
    assert (HincRight : increasing (sublist right finish values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := middle) (hi := finish) (lo' := right);
        try lia; exact PreH14).
    eapply MergePrefix_write_right__merge_cursor_step; try lia.
    + exact PreH22.
    + eapply MergePrefix_old_le_right__merge_cursor_step with
        (values := values) (buffer := buffer) (begin := begin)
        (middle := middle) (finish := finish) (left := left)
        (right := right) (output := output); [exact PreH22 |].
      apply Znth_head_in_sublist__merge_cursor_step; lia.
    + rewrite HleftNil. constructor.
    + eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincRight.
Qed.

Lemma proof_of_sort_prices_entail_wit_2_2 : sort_prices_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength scratch 100000 (replace_Znth output (Znth left values 0) buffer)).
  Intros_p HbuflenWrite.
  assert (Hbuflen : Zlength buffer = 100000) by (rewrite Zlength_replace_Znth in HbuflenWrite; exact HbuflenWrite).
  prop_apply_p (IntArray.full_Zlength prices 100000 values).
  Intros_p Hvalueslen.
  Exists values (replace_Znth output (Znth left values 0) buffer).
  split_pure_spatial.
  - cancel (IntArray.full scratch 100000 (replace_Znth output (Znth left values 0) buffer)).
    cancel (IntArray.full prices 100000 values).
  - split_pures; [ dump_pre_spatial; solve [assumption | lia] .. | ].
    dump_pre_spatial.
    assert (HrightNil : sublist right finish values = nil) by
      (apply sublist_nil_by_range__merge_cursor_step; lia).
    assert (HincLeft : increasing (sublist left middle values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := begin) (hi := middle) (lo' := left);
        try lia; exact PreH14).
    eapply MergePrefix_write_left__merge_cursor_step; try lia.
    + exact PreH23.
    + eapply MergePrefix_old_le_left__merge_cursor_step with
        (values := values) (buffer := buffer) (begin := begin)
        (middle := middle) (finish := finish) (left := left)
        (right := right) (output := output); [exact PreH23 |].
      apply Znth_head_in_sublist__merge_cursor_step; lia.
    + eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincLeft.
    + rewrite HrightNil. constructor.
Qed.

Lemma proof_of_sort_prices_entail_wit_2_3 : sort_prices_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength scratch 100000 (replace_Znth output (Znth left values 0) buffer)).
  Intros_p HbuflenWrite.
  assert (Hbuflen : Zlength buffer = 100000) by (rewrite Zlength_replace_Znth in HbuflenWrite; exact HbuflenWrite).
  prop_apply_p (IntArray.full_Zlength prices 100000 values).
  Intros_p Hvalueslen.
  Exists values (replace_Znth output (Znth left values 0) buffer).
  split_pure_spatial.
  - cancel (IntArray.full scratch 100000 (replace_Znth output (Znth left values 0) buffer)).
    cancel (IntArray.full prices 100000 values).
  - split_pures; [ dump_pre_spatial; solve [assumption | lia] .. | ].
    dump_pre_spatial.
    assert (HincLeft : increasing (sublist left middle values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := begin) (hi := middle) (lo' := left);
        try lia; exact PreH15).
    assert (HincRight : increasing (sublist right finish values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := middle) (hi := finish) (lo' := right);
        try lia; exact PreH16).
    eapply MergePrefix_write_left__merge_cursor_step; try lia.
    + exact PreH24.
    + eapply MergePrefix_old_le_left__merge_cursor_step with
        (values := values) (buffer := buffer) (begin := begin)
        (middle := middle) (finish := finish) (left := left)
        (right := right) (output := output); [exact PreH24 |].
      apply Znth_head_in_sublist__merge_cursor_step; lia.
    + eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincLeft.
    + assert (HrightRest : Forall (fun element => Znth right values 0 <= element)
          (sublist (right + 1) finish values)) by
        (eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincRight).
      rewrite (sublist_split right finish (right + 1)) by lia.
      apply forall_app__merge_cursor_step.
      * rewrite (sublist_single 0 right values) by lia.
        simpl. constructor; [lia | constructor].
      * apply Forall_forall. intros element Helement.
        pose proof ((proj1 (Forall_forall _ _)) HrightRest element Helement) as Hre.
        simpl in Hre.
        exact (Z.le_trans _ _ _ PreH1 Hre).
Qed.

Lemma proof_of_sort_prices_entail_wit_2_4 : sort_prices_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength scratch 100000 (replace_Znth output (Znth right values 0) buffer)).
  Intros_p HbuflenWrite.
  assert (Hbuflen : Zlength buffer = 100000) by (rewrite Zlength_replace_Znth in HbuflenWrite; exact HbuflenWrite).
  prop_apply_p (IntArray.full_Zlength prices 100000 values).
  Intros_p Hvalueslen.
  Exists values (replace_Znth output (Znth right values 0) buffer).
  split_pure_spatial.
  - cancel (IntArray.full scratch 100000 (replace_Znth output (Znth right values 0) buffer)).
    cancel (IntArray.full prices 100000 values).
  - split_pures; [ dump_pre_spatial; solve [assumption | lia] .. | ].
    dump_pre_spatial.
    assert (HincLeft : increasing (sublist left middle values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := begin) (hi := middle) (lo' := left);
        try lia; exact PreH15).
    assert (HincRight : increasing (sublist right finish values)) by
      (eapply increasing_sublist_weaken__merge_cursor_step with
        (values := values) (lo := middle) (hi := finish) (lo' := right);
        try lia; exact PreH16).
    eapply MergePrefix_write_right__merge_cursor_step; try lia.
    + exact PreH24.
    + eapply MergePrefix_old_le_right__merge_cursor_step with
        (values := values) (buffer := buffer) (begin := begin)
        (middle := middle) (finish := finish) (left := left)
        (right := right) (output := output); [exact PreH24 |].
      apply Znth_head_in_sublist__merge_cursor_step; lia.
    + assert (HleftRest : Forall (fun element => Znth left values 0 <= element)
          (sublist (left + 1) middle values)) by
        (eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincLeft).
      rewrite (sublist_split left middle (left + 1)) by lia.
      apply forall_app__merge_cursor_step.
      * rewrite (sublist_single 0 left values) by lia.
        simpl. constructor; [lia | constructor].
      * apply Forall_forall. intros element Helement.
        pose proof ((proj1 (Forall_forall _ _)) HleftRest element Helement) as Hle.
        simpl in Hle.
        assert (Hrl : Znth right values 0 <= Znth left values 0) by lia.
        exact (Z.le_trans _ _ _ Hrl Hle).
    + eapply increasing_head_le_sublist__merge_cursor_step; try lia; exact HincRight.
Qed.

Lemma proof_of_sort_prices_entail_wit_3 : sort_prices_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength prices 100000 values).
  Intros_p HlenValues.
  destruct PreH21 as [HmergeEq [HmergePerm [HmergeInc HmergeBound]]].
  assert (Hout : output = finish) by lia.
  assert (HleftDone : left = middle) by lia.
  assert (HrightDone : right = finish) by lia.
  assert (HbufferInc : increasing (sublist begin finish buffer)) by
    (rewrite Hout in HmergeInc; exact HmergeInc).
  assert (HpermValuesBuffer : Permutation (sublist begin finish values)
      (sublist begin finish buffer)).
  { pose proof HmergePerm as HpermLocal.
    rewrite HleftDone, HrightDone, Hout in HpermLocal.
    rewrite <- (sublist_split begin finish middle values) in HpermLocal by lia.
    exact HpermLocal. }
  assert (Hforall_perm__merged_copy : forall (P : Z -> Prop) (l1 l2 : list Z),
      Permutation l1 l2 -> Forall P l1 -> Forall P l2).
  { intros P l1 l2 Hperm; induction Hperm; intros Hforall.
    - exact Hforall.
    - inversion Hforall as [| ? ? Hhead Htail]; subst.
      constructor; [exact Hhead | apply IHHperm; exact Htail].
    - inversion Hforall as [| ? ? Hhead Htail]; subst.
      inversion Htail as [| ? ? Hhead2 Htail2]; subst.
      constructor; [exact Hhead2 | constructor; [exact Hhead | exact Htail2]].
    - apply IHHperm2; apply IHHperm1; exact Hforall. }
  Exists values buffer values.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&("left")) left).
    sep_apply_l_atomic (store_int_undef_store_int (&("right")) right).
    cancel (IntArray.full prices 100000 values).
    cancel (IntArray.full scratch 100000 buffer).
    cancel (&("left") # Int |->_).
    cancel (&("right") # Int |->_).
  - split_pures.
    all: dump_pre_spatial.
    + exact PreH2.
    + exact PreH3.
    + exact PreH4.
    + exact PreH5.
    + exact PreH6.
    + lia.
    + lia.
    + exact PreH7.
    + exact HlenValues.
    + exact PreH10.
    + exact PreH11.
    + exact HbufferInc.
    + exact HpermValuesBuffer.
    + eapply Hforall_perm__merged_copy; [exact HpermValuesBuffer | exact PreH8].
    + eapply Hforall_perm__merged_copy; [exact HpermValuesBuffer | exact PreH9].
    + intros index Hindex.
      right. split.
      * lia.
      * reflexivity.
Qed.

Lemma proof_of_sort_prices_entail_wit_4 : sort_prices_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength prices 100000
    (replace_Znth output (Znth output buffer 0) values)).
  Intros_p HlenUpdated.
  assert (Hreplace_length__merged_copy : forall (l : list Z) (position value : Z),
      0 <= position ->
      position < Zlength l ->
      Zlength (replace_Znth position value l) = Zlength l).
  { intros l position value Hnonnegative HinRange.
    unfold replace_Znth.
    assert (HnatRange : (Z.to_nat position < length l)%nat).
    { rewrite Zlength_correct in HinRange; lia. }
    assert (HnatLength : forall (positionNat : nat) (lNat : list Z) (valueNat : Z),
        (positionNat < length lNat)%nat ->
        length (replace_nth positionNat lNat valueNat) = length lNat).
    { induction positionNat as [| positionTail IH]; intros lNat valueNat Hnat.
      - destruct lNat as [| headNat tailNat]; simpl in *; [lia | reflexivity].
      - destruct lNat as [| headNat tailNat]; simpl in *; [lia |].
        simpl. f_equal. apply IH. lia. }
    rewrite !Zlength_correct.
    apply f_equal.
    apply HnatLength.
    exact HnatRange. }
  assert (HindexValues : 0 <= output < Zlength values).
  { assert (Hnonnegative : 0 <= output) by lia.
    destruct (Z_lt_ge_dec output (Zlength values)) as [HinRange | HoutsideRange].
    - exact (conj Hnonnegative HinRange).
    - exfalso.
      rewrite replace_Znth_nothing in HlenUpdated by lia.
      lia. }
  assert (HlenValues : Zlength values = 100000).
  { pose proof (Hreplace_length__merged_copy values output
      (Znth output buffer 0) (proj1 HindexValues) (proj2 HindexValues)) as Hpreserve.
    lia. }
  Exists merged buffer (replace_Znth output (Znth output buffer 0) values).
  split_pure_spatial.
  - cancel (IntArray.full prices 100000
      (replace_Znth output (Znth output buffer 0) values)).
    cancel (IntArray.full scratch 100000 buffer).
  - split_pures.
    all: dump_pre_spatial.
    + exact PreH2.
    + exact PreH3.
    + exact PreH4.
    + exact PreH5.
    + exact PreH6.
    + lia.
    + lia.
    + exact PreH9.
    + exact PreH10.
    + exact PreH11.
    + exact PreH12.
    + exact PreH13.
    + exact PreH14.
    + exact PreH15.
    + exact PreH16.
    + intros index Hindex.
      destruct (Z.eq_dec index output) as [Hsame | Hdifferent].
      * subst index.
        left. split.
        { split; lia. }
        { rewrite (Znth_replace_Znth_Same 0 values output
            (Znth output buffer 0)) by exact HindexValues.
          reflexivity. }
      * pose proof (PreH17 index Hindex) as Hold.
        destruct Hold as [[HrangeOld HeqBuffer] | [HoutsideOld HeqMerged]].
        { left. split.
          { split; [exact (proj1 HrangeOld) | lia]. }
          { rewrite (Znth_replace_Znth_Diff 0 values output index
              (Znth output buffer 0)) by
              (first [exact HindexValues | lia | (intro Heq; apply Hdifferent; lia)]).
            exact HeqBuffer. } }
        { right. split.
          { destruct HoutsideOld as [HleftOutside | HrightOutside].
            - left; exact HleftOutside.
            - right; lia. }
          { rewrite (Znth_replace_Znth_Diff 0 values output index
              (Znth output buffer 0)) by
              (first [exact HindexValues | lia | (intro Heq; apply Hdifferent; lia)]).
            exact HeqMerged. } }
Qed.

Lemma proof_of_sort_prices_return_wit_1 : sort_prices_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength prices 100000 original).
  Intros_p Hlen.
  Exists original initial_buffer.
  split_pure_spatial.
  - cancel (IntArray.full prices 100000 original).
    cancel (IntArray.full scratch 100000 initial_buffer).
  - split_pures.
    all: dump_pre_spatial.
    + exact Hlen.
    + apply Permutation_refl.
    + assert (finish - begin = 0 \/ finish - begin = 1) as [Hcase | Hcase] by lia.
      * assert (finish = begin) by lia.
        subst finish.
        replace (sublist begin begin original) with (@nil Z) by
          (symmetry; unfold sublist; apply skipn_all2; rewrite length_firstn; lia).
        unfold increasing, increasing_aux; simpl; exact I.
      * assert (finish = begin + 1) by lia.
        subst finish.
        rewrite (@sublist_single Z 0 begin original) by lia.
        unfold increasing, increasing_aux; simpl; exact I.
    + intros index Hbounds. reflexivity.
Qed.

Lemma proof_of_sort_prices_return_wit_2_split_goal_1 : sort_prices_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH17 index (proj1 H)) as Hcopy.
  specialize (PreH12 index H) as Hmerged.
  destruct Hcopy as [[Hlo Hhi] _ | [Hout Heqmerged]].
  - lia.
  - rewrite Heqmerged, Hmerged. reflexivity.
Qed.

Lemma proof_of_sort_prices_return_wit_2_split_goal_2 : sort_prices_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : output = finish) by lia.
  assert (Hsubfull : forall l : list Z,
    0 <= begin < finish ->
    Zlength (sublist begin finish l) = finish - begin ->
    finish <= Zlength l).
  { intros l Hrange Hlen.
    rewrite Zlength_sublist' in Hlen.
    replace (finish - begin) with
      (Z.of_nat (Z.to_nat finish - Z.to_nat begin)) in Hlen.
    2:{ rewrite Nat2Z.inj_sub by lia. rewrite !Z2Nat.id by lia. lia. }
    apply Nat2Z.inj in Hlen.
    destruct (Nat.leb (Z.to_nat finish) (length l)) eqn:Hcmp.
    - apply Nat.leb_le in Hcmp.
      rewrite Zlength_correct.
      apply Nat2Z.inj_le in Hcmp.
      rewrite Z2Nat.id in Hcmp by lia.
      exact Hcmp.
    - apply Nat.leb_gt in Hcmp.
      rewrite Nat.min_r in Hlen by lia.
      lia. }
  assert (HlenBSub : Zlength (sublist begin finish buffer) =
      finish - begin).
  { pose proof (Permutation_length PreH14) as HPnat.
    assert (HPZ : Zlength (sublist begin finish merged) =
        Zlength (sublist begin finish buffer)) by
      (rewrite !Zlength_correct; rewrite HPnat; reflexivity).
    rewrite Zlength_sublist in HPZ by lia.
    lia. }
  assert (HlenB : finish <= Zlength buffer) by
    (apply Hsubfull; [lia | exact HlenBSub]).
  assert (HlenV : finish <= Zlength values).
  { pose (lastIndex := finish - 1).
    destruct (Z_lt_ge_dec lastIndex (Zlength values)) as [Hok | Hbad].
    - unfold lastIndex in Hok; lia.
    - specialize (PreH17 lastIndex).
      assert (Hidx0 : 0 <= lastIndex < 100000) by (unfold lastIndex; lia).
      specialize (PreH17 Hidx0) as Hcopy.
      destruct Hcopy as [[HrangeLast Heq] | [HoutsideLast HeqMergedLast]].
      + exfalso.
        assert (HvalDefault : Znth lastIndex values 0 = 0) by
          (unfold Znth; apply nth_overflow; apply Nat2Z.inj_le;
           rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia).
        assert (HidxZ : 0 <= lastIndex - begin <
            Zlength (sublist begin finish buffer)) by
          (rewrite HlenBSub; unfold lastIndex; lia).
        assert (HidxNat : (Z.to_nat (lastIndex - begin) <
            length (sublist begin finish buffer))%nat).
        { assert (Hz : Z.of_nat (Z.to_nat (lastIndex - begin)) <
              Z.of_nat (length (sublist begin finish buffer))).
          { rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            exact (proj2 HidxZ). }
          apply Nat2Z.inj_lt in Hz.
          exact Hz. }
        pose proof (proj1 (@Forall_nth Z (fun value => 1 <= value)
          (sublist begin finish buffer)) PreH15
          (Z.to_nat (lastIndex - begin)) 0 HidxNat) as HposSub.
        change (1 <= Znth (lastIndex - begin)
          (sublist begin finish buffer) 0) in HposSub.
        rewrite Znth_sublist in HposSub by lia.
        replace (lastIndex - begin + begin) with lastIndex in HposSub by lia.
        rewrite HvalDefault in Heq.
        lia.
      + exfalso. lia. }
  assert (Hslice : sublist begin finish values =
      sublist begin finish buffer).
  { apply (proj2 (list_eq_ext (sublist begin finish values)
      (sublist begin finish buffer) 0)).
    split.
    - rewrite !Zlength_sublist by lia. reflexivity.
    - intros idx HidxRange.
      rewrite Zlength_sublist in HidxRange by lia.
      rewrite !Znth_sublist by lia.
      specialize (PreH17 (idx + begin) ltac:(lia)) as Hcopy.
      destruct Hcopy as [[HrangeSlice HeqSlice] | [HoutsideSlice HeqMergedSlice]].
      + exact HeqSlice.
      + exfalso. lia. }
  rewrite Hslice.
  exact PreH13.
Qed.

Lemma proof_of_sort_prices_return_wit_2_split_goal_3 : sort_prices_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hout : output = finish) by lia.
  assert (Hsubfull : forall l : list Z,
    0 <= begin < finish ->
    Zlength (sublist begin finish l) = finish - begin ->
    finish <= Zlength l).
  { intros l HrangeLocal HlenLocal.
    rewrite Zlength_sublist' in HlenLocal.
    replace (finish - begin) with
      (Z.of_nat (Z.to_nat finish - Z.to_nat begin)) in HlenLocal.
    2:{ rewrite Nat2Z.inj_sub by lia. rewrite !Z2Nat.id by lia. lia. }
    apply Nat2Z.inj in HlenLocal.
    destruct (Nat.leb (Z.to_nat finish) (length l)) eqn:Hcmp.
    - apply Nat.leb_le in Hcmp.
      rewrite Zlength_correct.
      apply Nat2Z.inj_le in Hcmp.
      rewrite Z2Nat.id in Hcmp by lia.
      exact Hcmp.
    - apply Nat.leb_gt in Hcmp.
      rewrite Nat.min_r in HlenLocal by lia.
      lia. }
  assert (HlenBSub : Zlength (sublist begin finish buffer) =
      finish - begin).
  { pose proof (Permutation_length PreH14) as HPnat.
    assert (HPZ : Zlength (sublist begin finish merged) =
        Zlength (sublist begin finish buffer)) by
      (rewrite !Zlength_correct; rewrite HPnat; reflexivity).
    rewrite Zlength_sublist in HPZ by lia.
    lia. }
  assert (HlenB : finish <= Zlength buffer) by
    (apply Hsubfull; [lia | exact HlenBSub]).
  assert (HlenV : finish <= Zlength values).
  { pose (lastIndex := finish - 1).
    destruct (Z_lt_ge_dec lastIndex (Zlength values)) as [Hok | Hbad].
    - unfold lastIndex in Hok; lia.
    - assert (Hidx0 : 0 <= lastIndex < 100000) by (unfold lastIndex; lia).
      pose proof (PreH17 lastIndex Hidx0) as Hcopy.
      destruct Hcopy as [[HrangeLast Heq] | [HoutsideLast HeqMergedLast]].
      + exfalso.
        assert (HvalDefault : Znth lastIndex values 0 = 0) by
          (unfold Znth; apply nth_overflow; apply Nat2Z.inj_le;
           rewrite Z2Nat.id by lia; rewrite <- Zlength_correct; lia).
        assert (HidxZ : 0 <= lastIndex - begin <
            Zlength (sublist begin finish buffer)) by
          (rewrite HlenBSub; unfold lastIndex; lia).
        assert (HidxNat : (Z.to_nat (lastIndex - begin) <
            length (sublist begin finish buffer))%nat).
        { assert (Hz : Z.of_nat (Z.to_nat (lastIndex - begin)) <
              Z.of_nat (length (sublist begin finish buffer))).
          { rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            exact (proj2 HidxZ). }
          apply Nat2Z.inj_lt in Hz.
          exact Hz. }
        pose proof (proj1 (@Forall_nth Z (fun value => 1 <= value)
          (sublist begin finish buffer)) PreH15
          (Z.to_nat (lastIndex - begin)) 0 HidxNat) as HposSub.
        change (1 <= Znth (lastIndex - begin)
          (sublist begin finish buffer) 0) in HposSub.
        rewrite Znth_sublist in HposSub by lia.
        replace (lastIndex - begin + begin) with lastIndex in HposSub by lia.
        rewrite HvalDefault in Heq.
        lia.
      + exfalso. lia. }
  assert (Hslice : sublist begin finish values =
      sublist begin finish buffer).
  { apply (proj2 (list_eq_ext (sublist begin finish values)
      (sublist begin finish buffer) 0)).
    split.
    - rewrite !Zlength_sublist by lia. reflexivity.
    - intros idx HidxRange.
      rewrite Zlength_sublist in HidxRange by lia.
      rewrite !Znth_sublist by lia.
      pose proof (PreH17 (idx + begin) ltac:(lia)) as HcopySlice.
      destruct HcopySlice as [[HrangeSlice HeqSlice] | [HoutsideSlice HeqMergedSlice]].
      + exact HeqSlice.
      + exfalso. lia. }
  rewrite Hslice.
  eapply Permutation_trans; [exact PreH11 | exact PreH14].
Qed.

Lemma proof_of_sort_prices_return_wit_2 : sort_prices_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_prices_return_wit_2_split_goal_1.
  - Goal_apply proof_of_sort_prices_return_wit_2_split_goal_2.
  - Goal_apply proof_of_sort_prices_return_wit_2_split_goal_3.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_1 : sort_prices_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_2 : sort_prices_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_3 : sort_prices_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength prices 100000 original).
  Intros_p HlenZ.
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  dump_pre_spatial.
  eapply Forall_sublist__recursive_sort_entry with
    (lo := begin) (hi := begin + (finish - begin) ÷ 2)
    (a := begin) (b := finish) (c := finish);
    [lia | lia | lia | lia | lia | lia | exact PreH11].
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_4 : sort_prices_partial_solve_wit_1_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength prices 100000 original).
  Intros_p HlenZ.
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  dump_pre_spatial.
  eapply Forall_sublist__recursive_sort_entry with
    (lo := begin) (hi := begin + (finish - begin) ÷ 2)
    (a := begin) (b := finish) (c := finish);
    [lia | lia | lia | lia | lia | lia | exact PreH12].
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_1_pure : sort_prices_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_3.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_1_pure_split_goal_4.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_1 : sort_prices_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_2 : sort_prices_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_3 : sort_prices_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength prices 100000 sorted).
  Intros_p HlenSorted.
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (HrightEq : sublist (begin + (finish - begin) ÷ 2) finish sorted =
      sublist (begin + (finish - begin) ÷ 2) finish original) by
    (apply sublist_eq_Znth__recursive_sort_entry; try lia;
     intros index Hrange; apply PreH10;
     destruct Hrange as [HloIndex HhiIndex];
     split; [split; lia | right; lia]).
  dump_pre_spatial.
  rewrite HrightEq.
  eapply Forall_sublist__recursive_sort_entry with
    (lo := begin + (finish - begin) ÷ 2) (hi := finish)
    (a := begin) (b := finish) (c := finish);
    [lia | lia | lia | lia | lia | lia | exact PreH15].
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_4 : sort_prices_partial_solve_wit_2_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength prices 100000 sorted).
  Intros_p HlenSorted.
  assert (Hqnon : 0 <= (finish - begin) ÷ 2) by
    (apply quot2_nonneg__recursive_sort_entry; lia).
  assert (Hqle : (finish - begin) ÷ 2 <= finish - begin) by
    (apply quot2_le_self__recursive_sort_entry; lia).
  assert (HrightEq : sublist (begin + (finish - begin) ÷ 2) finish sorted =
      sublist (begin + (finish - begin) ÷ 2) finish original) by
    (apply sublist_eq_Znth__recursive_sort_entry; try lia;
     intros index Hrange; apply PreH10;
     destruct Hrange as [HloIndex HhiIndex];
     split; [split; lia | right; lia]).
  dump_pre_spatial.
  rewrite HrightEq.
  eapply Forall_sublist__recursive_sort_entry with
    (lo := begin + (finish - begin) ÷ 2) (hi := finish)
    (a := begin) (b := finish) (c := finish);
    [lia | lia | lia | lia | lia | lia | exact PreH16].
Qed.

Lemma proof_of_sort_prices_partial_solve_wit_2_pure : sort_prices_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_3.
  - Goal_apply proof_of_sort_prices_partial_solve_wit_2_pure_split_goal_4.
Qed.

Lemma proof_of_maximum_candies_safety_wit_3_split_goal_1 : maximum_candies_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 original_odd).
  Intros_p Hlen0.
  prop_apply_p (IntArray.full_Zlength even_prices 100000 original_even).
  Intros_p Hlen1.
  dump_pre_spatial.
  assert (hforall_znth : forall (bound : Z -> Prop) (values : list Z) (index : Z),
      Forall bound values -> 0 <= index < Zlength values -> bound (Znth index values 0)).
  { intros bound values.
    induction values as [| value values ih]; intros index hall hrange.
    - rewrite Zlength_nil in hrange; exfalso; lia.
    - inversion hall as [| head tail hhead htail]; subst.
      destruct (Z.eq_dec index 0) as [hzero | hnonzero].
      + subst index; rewrite Znth0_cons; exact hhead.
      + rewrite Znth_cons by lia.
        apply (ih (index - 1) htail).
        rewrite Zlength_cons in hrange; lia. }
  pose proof (hforall_znth _ _ kind PreH12 ltac:(rewrite Zlength_sublist by lia; lia)) as hodd.
  rewrite Znth_sublist0 in hodd by lia.
  pose proof (hforall_znth _ _ kind PreH14 ltac:(rewrite Zlength_sublist by lia; lia)) as heven.
  rewrite Znth_sublist0 in heven by lia.
  apply Z.ge_le in hodd.
  apply Z.ge_le in heven.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_3_split_goal_2 : maximum_candies_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 original_odd).
  Intros_p Hlen0.
  prop_apply_p (IntArray.full_Zlength even_prices 100000 original_even).
  Intros_p Hlen1.
  dump_pre_spatial.
  assert (hforall_znth : forall (bound : Z -> Prop) (values : list Z) (index : Z),
      Forall bound values -> 0 <= index < Zlength values -> bound (Znth index values 0)).
  { intros bound values.
    induction values as [| value values ih]; intros index hall hrange.
    - rewrite Zlength_nil in hrange; exfalso; lia.
    - inversion hall as [| head tail hhead htail]; subst.
      destruct (Z.eq_dec index 0) as [hzero | hnonzero].
      + subst index; rewrite Znth0_cons; exact hhead.
      + rewrite Znth_cons by lia.
        apply (ih (index - 1) htail).
        rewrite Zlength_cons in hrange; lia. }
  pose proof (hforall_znth _ _ kind PreH11 ltac:(rewrite Zlength_sublist by lia; lia)) as hodd.
  rewrite Znth_sublist0 in hodd by lia.
  pose proof (hforall_znth _ _ kind PreH13 ltac:(rewrite Zlength_sublist by lia; lia)) as heven.
  rewrite Znth_sublist0 in heven by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_3 : maximum_candies_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_safety_wit_10_split_goal_1 : maximum_candies_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (hquot_nonneg : 0 <= budget / cheapest_pair).
  { apply Z_div_nonneg_nonneg; lia. }
  assert (hmul_le : cheapest_pair * (budget / cheapest_pair) <= budget).
  { apply Z.mul_div_le; lia. }
  assert (htwo_mul : 2 * (budget / cheapest_pair) <=
      cheapest_pair * (budget / cheapest_pair)).
  { apply Z.mul_le_mono_nonneg_r; assumption. }
  assert (htwo : 2 * (budget / cheapest_pair) <= budget).
  { eapply Z.le_trans; [exact htwo_mul | exact hmul_le]. }
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_10_split_goal_2 : maximum_candies_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  assert (hquot_nonneg : 0 <= budget / cheapest_pair).
  { apply Z_div_nonneg_nonneg; lia. }
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_10 : maximum_candies_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_safety_wit_14_split_goal_1 : maximum_candies_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hsorted_len.
  dump_pre_spatial.
  assert (Hprefix_len : Zlength (sublist 0 count sorted) = count) by
    (apply Zlength_sublist0; lia).
  assert (Hindex : 0 <= singles - 1 < Zlength (sublist 0 count sorted)) by lia.
  pose proof ((proj1 (Forall_forall _ _)) PreH13
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_lo.
  pose proof ((proj1 (Forall_forall _ _)) PreH14
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_hi.
  rewrite Znth_sublist0 in Hprice_lo by lia.
  rewrite Znth_sublist0 in Hprice_hi by lia.
  cbn in Hprice_lo, Hprice_hi.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_14_split_goal_2 : maximum_candies_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hsorted_len.
  dump_pre_spatial.
  assert (Hprefix_len : Zlength (sublist 0 count sorted) = count) by
    (apply Zlength_sublist0; lia).
  assert (Hindex : 0 <= singles - 1 < Zlength (sublist 0 count sorted)) by lia.
  pose proof ((proj1 (Forall_forall _ _)) PreH13
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_lo.
  rewrite Znth_sublist0 in Hprice_lo by lia.
  cbn in Hprice_lo.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_14 : maximum_candies_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_safety_wit_17_split_goal_1 : maximum_candies_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hsorted_len.
  dump_pre_spatial.
  assert (Hprefix_len : Zlength (sublist 0 count sorted) = count) by
    (apply Zlength_sublist0; lia).
  assert (Hindex : 0 <= singles - 1 < Zlength (sublist 0 count sorted)) by lia.
  pose proof ((proj1 (Forall_forall _ _)) PreH14
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_lo.
  rewrite Znth_sublist0 in Hprice_lo by lia.
  cbn in Hprice_lo.
  assert (Hremaining_nonneg :
    0 <= budget - (prefix_cost + Znth (singles - 1) sorted 0)) by lia.
  assert (Hremaining_le_budget :
    budget - (prefix_cost + Znth (singles - 1) sorted 0) <= budget) by lia.
  assert (Hquotient_nonneg :
    0 <= (budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) by
    (apply Z_div_nonneg_nonneg; lia).
  pose proof (Z.mul_div_le
    (budget - (prefix_cost + Znth (singles - 1) sorted 0)) cheapest_pair ltac:(lia)) as Hpair_mul.
  assert (Htwo_mul_le_pair_mul :
    2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) <=
      cheapest_pair * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair)) by
    (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Htwo_mul_le_remaining :
    2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) <=
      budget - (prefix_cost + Znth (singles - 1) sorted 0)) by lia.
  clear Hpair_mul Htwo_mul_le_pair_mul.
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_17_split_goal_2 : maximum_candies_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquotient_nonneg :
    0 <= (budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) by
    (apply Z_div_nonneg_nonneg; lia).
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_17 : maximum_candies_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_safety_wit_18_split_goal_1 : maximum_candies_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hsorted_len.
  dump_pre_spatial.
  assert (Hprefix_len : Zlength (sublist 0 count sorted) = count) by
    (apply Zlength_sublist0; lia).
  assert (Hindex : 0 <= singles - 1 < Zlength (sublist 0 count sorted)) by lia.
  pose proof ((proj1 (Forall_forall _ _)) PreH14
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_lo.
  rewrite Znth_sublist0 in Hprice_lo by lia.
  cbn in Hprice_lo.
  assert (Hremaining_nonneg :
    0 <= budget - (prefix_cost + Znth (singles - 1) sorted 0)) by lia.
  assert (Hremaining_le_budget :
    budget - (prefix_cost + Znth (singles - 1) sorted 0) <= budget) by lia.
  assert (Hquotient_nonneg :
    0 <= (budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) by
    (apply Z_div_nonneg_nonneg; lia).
  pose proof (Z.mul_div_le
    (budget - (prefix_cost + Znth (singles - 1) sorted 0)) cheapest_pair ltac:(lia)) as Hpair_mul.
  assert (Htwo_mul_le_pair_mul :
    2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) <=
      cheapest_pair * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair)) by
    (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Htwo_mul_le_remaining :
    2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) <=
      budget - (prefix_cost + Znth (singles - 1) sorted 0)) by lia.
  clear Hpair_mul Htwo_mul_le_pair_mul.
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_18_split_goal_2 : maximum_candies_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hquotient_nonneg :
    0 <= (budget - (prefix_cost + Znth (singles - 1) sorted 0)) / cheapest_pair) by
    (apply Z_div_nonneg_nonneg; lia).
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_18 : maximum_candies_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_safety_wit_20_split_goal_1 : maximum_candies_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hsorted_len.
  dump_pre_spatial.
  assert (Hprefix_len : Zlength (sublist 0 count sorted) = count) by
    (apply Zlength_sublist0; lia).
  assert (Hindex : 0 <= singles - 1 < Zlength (sublist 0 count sorted)) by lia.
  pose proof ((proj1 (Forall_forall _ _)) PreH14
    (Znth (singles - 1) (sublist 0 count sorted) 0)
    ltac:(unfold Znth; apply nth_In; rewrite Zlength_correct in Hindex; lia)) as Hprice_lo.
  rewrite Znth_sublist0 in Hprice_lo by lia.
  cbn in Hprice_lo.
  assert (Hremaining_nonneg :
    0 <= budget - (prefix_cost + Znth (singles - 1) sorted 0)) by lia.
  assert (Hremaining_le_budget :
    budget - (prefix_cost + Znth (singles - 1) sorted 0) <= budget) by lia.
  lia.
Qed.

Lemma proof_of_maximum_candies_safety_wit_20_split_goal_2 : maximum_candies_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_maximum_candies_safety_wit_20 : maximum_candies_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_maximum_candies_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_maximum_candies_entail_wit_1_split_goal_1 : maximum_candies_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset.
  exists 2000000000.
  split.
  - split.
    + left; auto.
    + intros value hvalue.
      destruct hvalue as [hsentinel | hexists].
      * rewrite hsentinel; lia.
      * destruct hexists as [idx [hbad hv]].
        destruct hbad as [hlo hhi].
        exfalso; lia.
  - auto.
Qed.

Lemma proof_of_maximum_candies_entail_wit_1 : maximum_candies_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_maximum_candies_entail_wit_2_1 : maximum_candies_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 original_odd).
  Intros_p Hlen0.
  prop_apply_p (IntArray.full_Zlength even_prices 100000 original_even).
  Intros_p Hlen1.
  prop_apply_p (IntArray.full_Zlength scratch 100000 initial_buffer).
  Intros_p Hlen2.
  assert (hforall_znth : forall (bound : Z -> Prop) (values : list Z) (index : Z),
      Forall bound values -> 0 <= index < Zlength values -> bound (Znth index values 0)).
  { intros bound values.
    induction values as [| value values ih]; intros index hall hrange.
    - rewrite Zlength_nil in hrange; exfalso; lia.
    - inversion hall as [| head tail hhead htail]; subst.
      destruct (Z.eq_dec index 0) as [hzero | hnonzero].
      + subst index; rewrite Znth0_cons; exact hhead.
      + rewrite Znth_cons by lia.
        apply (ih (index - 1) htail).
        rewrite Zlength_cons in hrange; lia. }
  pose proof (hforall_znth _ _ kind PreH12 ltac:(rewrite Zlength_sublist by lia; lia)) as hoddlow.
  rewrite Znth_sublist0 in hoddlow by lia.
  pose proof (hforall_znth _ _ kind PreH13 ltac:(rewrite Zlength_sublist by lia; lia)) as hoddhigh.
  rewrite Znth_sublist0 in hoddhigh by lia.
  pose proof (hforall_znth _ _ kind PreH14 ltac:(rewrite Zlength_sublist by lia; lia)) as hevenlow.
  rewrite Znth_sublist0 in hevenlow by lia.
  pose proof (hforall_znth _ _ kind PreH15 ltac:(rewrite Zlength_sublist by lia; lia)) as hevenhigh.
  rewrite Znth_sublist0 in hevenhigh by lia.
  apply Z.ge_le in hoddhigh.
  apply Z.ge_le in hevenhigh.
  assert (hcheapest : CheapestPairPrefix original_odd original_even
      (kind + 1) (Znth kind original_odd 0 + Znth kind original_even 0)).
  { unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset in *.
    destruct PreH11 as [old_value [hold_obj hold_eq]].
    destruct hold_obj as [hold_mem hold_min].
    exists (Znth kind original_odd 0 + Znth kind original_even 0).
    split.
    - split.
      + right; exists kind; split; [lia | auto].
      + intros value hvalue.
        destruct hvalue as [hsentinel | hexists].
        * rewrite hsentinel; lia.
        * destruct hexists as [idx [hidx hv]].
          assert (idx < kind \/ idx = kind) by lia.
          destruct H as [hlt | heq].
          -- assert (cheapest_pair <= Znth idx original_odd 0 + Znth idx original_even 0).
             { specialize (hold_min (Znth idx original_odd 0 + Znth idx original_even 0)
                 (or_intror (ex_intro _ idx (conj (conj (proj1 hidx) hlt) eq_refl)))).
               rewrite hold_eq in hold_min.
               exact hold_min. }
             rewrite hv; lia.
          -- subst idx; rewrite hv; lia.
    - auto. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; exact hcheapest.
Qed.

Lemma proof_of_maximum_candies_entail_wit_2_2_split_goal_1 : maximum_candies_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.ge_le in PreH1.
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset in *.
  destruct PreH11 as [old_value [hold_obj hold_eq]].
  destruct hold_obj as [hold_mem hold_min].
  exists cheapest_pair.
  split.
  - split.
    + destruct hold_mem as [hsentinel | hexists].
      * left; rewrite <- hold_eq; exact hsentinel.
      * destruct hexists as [idx [hidx hv]].
        right; exists idx; split; [lia |].
        rewrite <- hold_eq; exact hv.
    + intros value hvalue.
      destruct hvalue as [hsentinel | hexists].
      * subst value; lia.
      * destruct hexists as [idx [hidx hv]].
        assert (idx < kind \/ idx = kind) by lia.
        destruct H as [hlt | heq].
        -- specialize (hold_min (Znth idx original_odd 0 + Znth idx original_even 0)
             (or_intror (ex_intro _ idx (conj (conj (proj1 hidx) hlt) eq_refl)))).
           rewrite hold_eq in hold_min.
           rewrite hv; exact hold_min.
        -- subst idx; rewrite hv; exact PreH1.
  - auto.
Qed.

Lemma proof_of_maximum_candies_entail_wit_2_2 : maximum_candies_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_1 : maximum_candies_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PrefixBest, max_value_of_subset, max_object_of_subset.
  exists 0.
  split.
  - split.
    + repeat split; try lia.
      * pose proof (Zlength_nonneg (sublist 0 count sorted)); lia.
      * simpl. lia.
    + intros candidate Hcandidate.
      destruct Hcandidate as [[Hcandidate0 Hcandidate1] _].
      assert (candidate = 0) by lia.
      subst candidate.
      simpl. lia.
  - simpl.
    rewrite zdiv_equiv by lia.
    assert ((budget - 0) / cheapest_pair = budget / cheapest_pair) as Hquot by (f_equal; lia).
    rewrite Hquot.
    reflexivity.
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_2 : maximum_candies_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  remember (budget / cheapest_pair) as quotient eqn:Hquotient.
  remember (budget mod cheapest_pair) as remainder eqn:Hremainder.
  pose proof (Z_div_mod_eq_full budget cheapest_pair) as Hdivmod.
  rewrite <- Hquotient in Hdivmod.
  rewrite <- Hremainder in Hdivmod.
  pose proof (Z_mod_lt budget cheapest_pair ltac:(lia)) as Hmod.
  rewrite <- Hremainder in Hmod.
  pose proof (Z_div_pos budget cheapest_pair ltac:(lia) ltac:(lia)) as Hdivpos.
  rewrite <- Hquotient in Hdivpos.
  clear Hquotient Hremainder.
  nia.
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_3 : maximum_candies_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  remember (budget / cheapest_pair) as quotient eqn:Hquotient.
  pose proof (Z_div_pos budget cheapest_pair ltac:(lia) ltac:(lia)) as Hdivpos.
  rewrite <- Hquotient in Hdivpos.
  clear Hquotient.
  nia.
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_4 : maximum_candies_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_5 : maximum_candies_entail_wit_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_Forall; [exact PreH2 | exact PreH16].
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_6 : maximum_candies_entail_wit_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_Forall; [exact PreH2 | exact PreH15].
Qed.

Lemma proof_of_maximum_candies_entail_wit_3_split_goal_7 : maximum_candies_entail_wit_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (kind = count) by lia.
  subst kind.
  exact PreH14.
Qed.

Lemma proof_of_maximum_candies_entail_wit_3 : maximum_candies_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_3.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_4.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_5.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_6.
  - Goal_apply proof_of_maximum_candies_entail_wit_3_split_goal_7.
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_1 : maximum_candies_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p Hlen.
  assert (Zlength (sublist 0 count sorted) = count) as HprefixLen.
  { apply Zlength_sublist0; lia. }
  assert (Zlength (sublist 0 singles sorted) = singles) as HsingleLen.
  { apply Zlength_sublist0; lia. }
  assert (0 <= singles - 1 < Zlength (sublist 0 count sorted)) as HidxPrefix.
  { rewrite HprefixLen; lia. }
  pose proof (Forall_Znth__prefix_optimization (Z.le 1) 0
    (sublist 0 count sorted) (singles - 1) PreH15 HidxPrefix) as HpriceLowerPrefix.
  pose proof (Forall_Znth__prefix_optimization (Z.ge 1000000000) 0
    (sublist 0 count sorted) (singles - 1) PreH16 HidxPrefix) as HpriceUpperPrefix.
  rewrite Znth_sublist0 in HpriceLowerPrefix, HpriceUpperPrefix by lia.
  assert (sublist 0 singles (sublist 0 count sorted) =
          sublist 0 singles sorted) as Hsubsub.
  { apply sublist_prefix_of_prefix__prefix_optimization; lia. }
  assert (0 < singles) as HsinglePos by lia.
  pose proof (prefix_sum_snoc__prefix_optimization sorted singles HsinglePos) as Hsnoc.
  assert (prefix_cost + Znth (singles - 1) sorted 0 =
          sum (sublist 0 singles sorted)) as HcostSum.
  { rewrite PreH24. rewrite Hsnoc. reflexivity. }
  assert (prefix_cost + Znth (singles - 1) sorted 0 =
          sum (sublist 0 singles (sublist 0 count sorted))) as HcostSumPrefix.
  { rewrite Hsubsub. exact HcostSum. }
  assert (Forall (Z.le 1) (sublist 0 singles sorted)) as HnewLower.
  { rewrite <- Hsubsub.
    exact (Forall_sublist__prefix_optimization (Z.le 1)
      (sublist 0 count sorted) 0 singles PreH15). }
  assert (Forall (Z.ge 1000000000) (sublist 0 singles sorted)) as HnewUpper.
  { rewrite <- Hsubsub.
    exact (Forall_sublist__prefix_optimization (Z.ge 1000000000)
      (sublist 0 count sorted) 0 singles PreH16). }
  assert (sum (sublist 0 singles sorted) <= singles * 1000000000) as HsumBoundTerm.
  { apply (sum_at_most_bound__prefix_optimization
      (sublist 0 singles sorted) 1000000000 singles).
    { lia. }
    { lia. }
    { exact HnewUpper. }
    { apply prefix_sublist_length_le__prefix_optimization; lia. } }
  assert (singles * 1000000000 <= 100000000000000) as HsingleBound by nia.
  assert (prefix_cost + Znth (singles - 1) sorted 0 <= 100000000000000) as HcostBound.
  { rewrite HcostSum. lia. }
  assert (singles <= sum (sublist 0 singles sorted)) as HsumAtLeastSingles.
  { pose proof (sum_at_least_length__prefix_optimization
        (sublist 0 singles sorted) HnewLower) as Hleast.
    rewrite HsingleLen in Hleast.
    exact Hleast. }
  assert (singles <= prefix_cost + Znth (singles - 1) sorted 0) as HcostAtLeastSingles.
  { rewrite HcostSum. exact HsumAtLeastSingles. }
  assert (0 <= prefix_cost + Znth (singles - 1) sorted 0) as HcostNonneg by lia.
  assert (0 <= budget - (prefix_cost + Znth (singles - 1) sorted 0)) as Hremain by lia.
  assert (0 <= (budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair) as HquotNonneg.
  { apply quotient_nonneg__prefix_optimization; lia. }
  assert (0 <= singles + 2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair)) as HcandNonneg by nia.
  assert (2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair) <=
          budget - (prefix_cost + Znth (singles - 1) sorted 0)) as HdoubleQuot.
  { apply double_quotient_le__prefix_optimization; lia. }
  assert (singles + 2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair) <= budget) as HcandLe by nia.
  assert (answer < singles + 2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair)) as Himprove by lia.
  assert (PrefixBest (sublist 0 count sorted) budget cheapest_pair (singles + 1)
    (singles + 2 * ((budget - (prefix_cost + Znth (singles - 1) sorted 0)) ÷ cheapest_pair))) as HnewBest.
  { apply (PrefixBest_extend_improve__prefix_optimization
      (sublist 0 count sorted) budget cheapest_pair singles answer
      (prefix_cost + Znth (singles - 1) sorted 0)).
    { lia. }
    { lia. }
    { rewrite HprefixLen; lia. }
    { exact HcostSumPrefix. }
    { exact PreH2. }
    { exact PreH27. }
    { exact Himprove. } }
  Exists sorted buffer.
  split_pure_spatial.
  { sepcon_assoc_change. cancel. }
  { split_pures; dump_pre_spatial; try assumption; try lia;
      try exact HcostSum; try exact HcostNonneg; try exact HcostBound;
      try exact HcandNonneg; try exact HcandLe; try exact HnewBest;
      try (replace (singles + 1 - 1) with singles by lia; exact HcostSum). }
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_2_split_goal_1 : maximum_candies_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 < singles) as HsinglePos by lia.
  assert (sublist 0 singles (sublist 0 count sorted) =
          sublist 0 singles sorted) as Hsubsub.
  { apply sublist_prefix_of_prefix__prefix_optimization; lia. }
  pose proof (prefix_sum_snoc__prefix_optimization sorted singles HsinglePos) as Hsnoc.
  assert (prefix_cost + Znth (singles - 1) sorted 0 =
          sum (sublist 0 singles sorted)) as HcostSum.
  { rewrite PreH24. rewrite Hsnoc. reflexivity. }
  assert (prefix_cost + Znth (singles - 1) sorted 0 =
          sum (sublist 0 singles (sublist 0 count sorted))) as HcostSumPrefix.
  { rewrite Hsubsub. exact HcostSum. }
  apply (PrefixBest_extend_noimprove__prefix_optimization
      (sublist 0 count sorted) budget cheapest_pair singles answer
      (prefix_cost + Znth (singles - 1) sorted 0)).
  { lia. }
  { exact PreH27. }
  { exact HcostSumPrefix. }
  { exact PreH2. }
  { exact PreH1. }
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_2_split_goal_2 : maximum_candies_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 < singles) as HsinglePos by lia.
  pose proof (prefix_sum_snoc__prefix_optimization sorted singles HsinglePos) as Hsnoc.
  replace (singles + 1 - 1) with singles by lia.
  rewrite PreH24. rewrite Hsnoc. reflexivity.
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_2_split_goal_3 : maximum_candies_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 < singles) as HsinglePos by lia.
  assert (sublist 0 singles (sublist 0 count sorted) =
          sublist 0 singles sorted) as Hsubsub.
  { apply sublist_prefix_of_prefix__prefix_optimization; lia. }
  pose proof (prefix_sum_snoc__prefix_optimization sorted singles HsinglePos) as Hsnoc.
  assert (prefix_cost + Znth (singles - 1) sorted 0 =
          sum (sublist 0 singles sorted)) as HcostSum.
  { rewrite PreH24. rewrite Hsnoc. reflexivity. }
  assert (Forall (Z.ge 1000000000) (sublist 0 singles sorted)) as HnewUpper.
  { rewrite <- Hsubsub.
    exact (Forall_sublist__prefix_optimization (Z.ge 1000000000)
      (sublist 0 count sorted) 0 singles PreH16). }
  assert (sum (sublist 0 singles sorted) <= singles * 1000000000) as HsumBoundTerm.
  { apply (sum_at_most_bound__prefix_optimization
      (sublist 0 singles sorted) 1000000000 singles).
    { lia. }
    { lia. }
    { exact HnewUpper. }
    { apply prefix_sublist_length_le__prefix_optimization; lia. } }
  assert (singles * 1000000000 <= 100000000000000) as HsingleBound by nia.
  rewrite HcostSum.
  lia.
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_2_split_goal_4 : maximum_candies_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 <= singles - 1 < count) as HidxCount by lia.
  destruct (Z_lt_ge_dec (singles - 1) (Zlength (sublist 0 count sorted))) as [Hin | Hout].
  - assert (0 <= singles - 1 < Zlength (sublist 0 count sorted)) as HidxPrefix by lia.
    pose proof (Forall_Znth__prefix_optimization (Z.le 1) 0
      (sublist 0 count sorted) (singles - 1) PreH15 HidxPrefix) as Hzprefix.
    rewrite Znth_sublist0 in Hzprefix by lia.
    lia.
  - assert (Znth (singles - 1) sorted 0 = 0) as Hz.
    { rewrite <- (Znth_sublist0 0 (singles - 1) count sorted) by lia.
      apply Znth_out_of_range__prefix_optimization; lia. }
    lia.
Qed.

Lemma proof_of_maximum_candies_entail_wit_4_2 : maximum_candies_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_candies_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_maximum_candies_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_maximum_candies_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_maximum_candies_entail_wit_4_2_split_goal_4.
Qed.

Lemma proof_of_maximum_candies_return_wit_1 : maximum_candies_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p HsortedArrayLength.
  prop_apply_p (IntArray.full_Zlength even_prices 100000 original_even).
  Intros_p HevenArrayLength.
  set (odd := sublist 0 count original_odd) in *.
  set (even := sublist 0 count original_even) in *.
  set (sortedPrefix := sublist 0 count sorted) in *.
  assert (HsortedPrefixLength : Zlength sortedPrefix = count).
  { unfold sortedPrefix. apply Zlength_sublist0. Lia.lia. }
  assert (HevenLength : Zlength even = Zlength odd).
  { assert (HevenPrefixLength : Zlength even = count).
    { unfold even. apply Zlength_sublist0. Lia.lia. }
    assert (HpermutationLength :=
      Permutation_Zlength_local__alternating_purchase_optimum
        odd sortedPrefix PreH11).
    assert (HoddPrefixLength : Zlength odd = count) by Lia.lia.
    Lia.lia. }
  assert (HoddLength : Zlength odd = count).
  { assert (HpermutationLength :=
      Permutation_Zlength_local__alternating_purchase_optimum
        odd sortedPrefix PreH11).
    Lia.lia. }
  assert (HcheapestPrefixCount :
      CheapestPairPrefix odd even count cheapest_pair).
  { unfold odd, even. apply CheapestPairPrefix_prefix__alternating_purchase_optimum.
    exact PreH10. }
  assert (HcheapestPrefix : CheapestPairPrefix odd even (Zlength odd) cheapest_pair).
  { rewrite HoddLength. exact HcheapestPrefixCount. }
  assert (HoddNonempty : 0 < Zlength odd) by Lia.lia.
  assert (HpairPositive : 0 < cheapest_pair) by Lia.lia.
  assert (HsinglesEquation : singles = count + 1) by Lia.lia.
  pose proof (PrefixBest_attained__alternating_purchase_optimum
    odd even sortedPrefix budget cheapest_pair singles answer
    HevenLength HoddNonempty PreH16 PreH18 HcheapestPrefix HpairPositive
    PreH11 PreH12 PreH25) as Hattained.
  destruct Hattained as [witness [HwitnessLength
    [HwitnessNonnegative [HwitnessCost HwitnessSum]]]].
  Exists sorted buffer.
  split_pure_spatial.
  - cancel (IntArray.full even_prices 100000 original_even).
    cancel.
  - dump_pre_spatial.
    unfold MaximumAffordableCandyCount.
    exists witness.
    split.
    + split.
      * split; [exact HwitnessLength | split; [exact HwitnessNonnegative | exact HwitnessCost]].
      * intros candidate Hcandidate.
        destruct Hcandidate as [HcandidateLength [HcandidateNonnegative HcandidateCost]].
        pose (indicator := map (fun quantity => quantity - 2 * (quantity / 2)) candidate).
        assert (HindicatorProperty :
            Forall (fun value => value = 0 \/ value = 1) indicator).
        { unfold indicator. apply parity_indicator__alternating_purchase_optimum.
          exact HcandidateNonnegative. }
        assert (HindicatorBounds :=
          sum_indicator_bounds__alternating_purchase_optimum
            indicator HindicatorProperty).
        assert (HindicatorLength : Zlength indicator = Zlength odd).
        { unfold indicator. rewrite Zlength_map. Lia.lia. }
        assert (HcandidateSmall : sum indicator < singles).
        { assert (HupperOdd : sum indicator <= Zlength odd).
          { pose proof (proj2 HindicatorBounds) as Hupper.
            rewrite HindicatorLength in Hupper. exact Hupper. }
          Lia.lia. }
        rewrite HwitnessSum.
        exact (PrefixBest_quantity_upper__alternating_purchase_optimum
          odd even sortedPrefix candidate budget cheapest_pair singles answer
          HevenLength HcandidateLength HcandidateNonnegative HcheapestPrefix
          HcandidateCost HpairPositive PreH11 PreH12 PreH25 HcandidateSmall).
    + exact HwitnessSum.
Qed.

Lemma proof_of_maximum_candies_return_wit_2 : maximum_candies_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength odd_prices 100000 sorted).
  Intros_p HsortedArrayLength.
  prop_apply_p (IntArray.full_Zlength even_prices 100000 original_even).
  Intros_p HevenArrayLength.
  set (odd := sublist 0 count original_odd) in *.
  set (even := sublist 0 count original_even) in *.
  set (sortedPrefix := sublist 0 count sorted) in *.
  assert (HsortedPrefixLength : Zlength sortedPrefix = count).
  { unfold sortedPrefix. apply Zlength_sublist0. Lia.lia. }
  assert (HevenLength : Zlength even = Zlength odd).
  { assert (HevenPrefixLength : Zlength even = count).
    { unfold even. apply Zlength_sublist0. Lia.lia. }
    assert (HpermutationLength :=
      Permutation_Zlength_local__alternating_purchase_optimum
        odd sortedPrefix PreH12).
    assert (HoddPrefixLength : Zlength odd = count) by Lia.lia.
    Lia.lia. }
  assert (HoddLength : Zlength odd = count).
  { assert (HpermutationLength :=
      Permutation_Zlength_local__alternating_purchase_optimum
        odd sortedPrefix PreH12).
    Lia.lia. }
  assert (HcheapestPrefixCount :
      CheapestPairPrefix odd even count cheapest_pair).
  { unfold odd, even. apply CheapestPairPrefix_prefix__alternating_purchase_optimum.
    exact PreH11. }
  assert (HcheapestPrefix : CheapestPairPrefix odd even (Zlength odd) cheapest_pair).
  { rewrite HoddLength. exact HcheapestPrefixCount. }
  assert (HoddNonempty : 0 < Zlength odd) by Lia.lia.
  assert (HpairPositive : 0 < cheapest_pair) by Lia.lia.
  assert (HsortedNonnegative : Forall (Z.le 0) sortedPrefix).
  { apply Forall_nonnegative_of_positive__alternating_purchase_optimum.
    exact PreH14. }
  assert (HlimitLength : singles <= Zlength sortedPrefix) by Lia.lia.
  assert (HprefixNested : sublist 0 (singles - 1) sortedPrefix =
      sublist 0 (singles - 1) sorted).
  { unfold sortedPrefix. apply Zsublist_Zsublist00. Lia.lia. }
  assert (HZnthNested : Znth (singles - 1) sortedPrefix 0 =
      Znth (singles - 1) sorted 0).
  { unfold sortedPrefix.
    rewrite (Znth_sublist 0 0 (singles - 1) count sorted) by Lia.lia.
    replace ((singles - 1) + 0) with (singles - 1) by Lia.lia.
    reflexivity. }
  assert (HlimitUnaffordablePrefix :
      sum (sublist 0 (singles - 1) sortedPrefix) +
        Znth (singles - 1) sortedPrefix 0 > budget).
  { rewrite HprefixNested, HZnthNested. Lia.lia. }
  pose proof (PrefixBest_attained__alternating_purchase_optimum
    odd even sortedPrefix budget cheapest_pair singles answer
    HevenLength HoddNonempty PreH17 PreH19 HcheapestPrefix HpairPositive
    PreH12 PreH13 PreH26) as Hattained.
  destruct Hattained as [witness [HwitnessLength
    [HwitnessNonnegative [HwitnessCost HwitnessSum]]]].
  Exists sorted buffer.
  split_pure_spatial.
  - cancel (IntArray.full even_prices 100000 original_even).
    cancel.
  - dump_pre_spatial.
    unfold MaximumAffordableCandyCount.
    exists witness.
    split.
    + split.
      * split; [exact HwitnessLength | split; [exact HwitnessNonnegative | exact HwitnessCost]].
      * intros candidate Hcandidate.
        destruct Hcandidate as [HcandidateLength [HcandidateNonnegative HcandidateCost]].
        rewrite HwitnessSum.
        exact (PrefixBest_quantity_upper_unaffordable_tail__alternating_purchase_optimum
          odd even sortedPrefix candidate budget cheapest_pair singles answer
          HevenLength HcandidateLength HcandidateNonnegative HcheapestPrefix
          HcandidateCost HpairPositive PreH12 PreH13 HsortedNonnegative PreH26
          PreH7 HlimitLength HlimitUnaffordablePrefix).
    + exact HwitnessSum.
Qed.
