From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import array_cases_c_program.
#[local] Existing Instance array_cases_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_LLM Require Import array_cases_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_cases_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Local Open Scope sac.

Lemma proof_of_arr_sum_entail_wit_1_split_goal_1 : arr_sum_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_entail_wit_2_split_goal_1 : arr_sum_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH7.
  assert (Hplen : Z.of_nat (length (sublist 0 i l)) <= i).
  { unfold sublist. simpl. rewrite length_firstn. lia. }
  assert (Hbounded : forall j, 0 <= j -> 0 <= Znth j (sublist 0 i l) 0 <= 99).
  { intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hjlt | Hjge].
    - rewrite Znth_sublist0 by lia.
      specialize (PreH6 j ltac:(lia)). lia.
    - unfold Znth. rewrite nth_overflow by lia. lia. }
  pose proof (sum_bound 99 (sublist 0 i l) Hbounded) as Hsum.
  pose proof (PreH6 i ltac:(lia)) as Hcur.
  rewrite unsigned_last_nbits_eq by (change (0 <= sum (sublist 0 i l) + Znth i l 0 < 4294967296); lia).
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app, (sublist_single 0 i l) by lia.
    cbn [sum fold_right]. lia.
  - unfold sublist. simpl.
    rewrite !firstn_all2 by (rewrite Zlength_correct in Hout; lia).
    unfold Znth. rewrite nth_overflow by (rewrite Zlength_correct in Hout; lia).
    lia.
Qed.

Lemma proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_return_wit_1_split_goal_1 : arr_sum_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (UIntArray.full_Zlength a n l).
  Intros_p Hlen.
  assert (i = n) by lia. subst i.
  rewrite sublist_self in * by lia.
  split_pure_spatial; [cancel | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_array_copy1_entail_wit_1_split_goal_1 : array_copy1_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_array_copy1_entail_wit_1 : array_copy1_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_copy1_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_array_copy1_entail_wit_2_split_goal_1 : array_copy1_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_array_copy1_entail_wit_2 : array_copy1_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength src n l).
  Intros_p Hlen.
  assert (Hprefix : sublist 0 i l ++ (Znth i l 0 :: nil) = sublist 0 (i + 1) l).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity. }
  rewrite Hprefix.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_copy1_return_wit_1_split_goal_1 : array_copy1_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_array_copy1_return_wit_1 : array_copy1_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength src n l).
  Intros_p Hlen.
  assert (i = n) by lia. subst i.
  rewrite sublist_self by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full dest 0 n l).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  cancel.
Qed.

Lemma proof_of_array_concat_entail_wit_1_split_goal_1 : array_concat_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_array_concat_entail_wit_1 : array_concat_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_concat_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_array_concat_entail_wit_2_split_goal_1 : array_concat_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_array_concat_entail_wit_2 : array_concat_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l1).
  Intros_p Hlen.
  assert (Hprefix : sublist 0 i l1 ++ (Znth i l1 0 :: nil) = sublist 0 (i + 1) l1).
  { rewrite (sublist_split 0 (i + 1) i l1) by lia.
    rewrite (sublist_single 0 i l1) by lia.
    reflexivity. }
  rewrite Hprefix.
  split_pure_spatial.
  - repeat progress cancel; try reflexivity.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_concat_entail_wit_3_split_goal_spatial : array_concat_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_array_concat_entail_wit_3 : array_concat_entail_wit_3.
Proof.
	LLM_pre_process ltac:(int_auto).
	prop_apply (IntArray.full_length a).
	Intros_p Hlen.
	assert (Hi : i = n) by lia.
	subst i.
	assert (Hlen1 : Zlength l1 = n) by (pose proof (Zlength_correct l1); lia).
	rewrite (sublist_self l1 n) by exact (eq_sym Hlen1).
	change (sublist 0 0 l2) with (@nil Z).
	rewrite app_nil_r.
	replace (n + 0) with n by lia.
	split_pure_spatial.
	- cancel (IntArray.seg ret 0 n l1).
	  cancel (IntArray.full a n l1).
	  cancel (IntArray.undef_seg ret n (n + m)).
	  cancel (IntArray.full b m l2).
	- split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_concat_entail_wit_4_split_goal_spatial : array_concat_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_array_concat_entail_wit_4 : array_concat_entail_wit_4.
Proof.
	LLM_pre_process ltac:(int_auto).
	prop_apply (IntArray.full_Zlength b).
	Intros_p Hlen.
	replace (l1 ++ sublist 0 (i + 1) l2) with ((l1 ++ sublist 0 i l2) ++ Znth i l2 0 :: nil).
	2: {
		rewrite (sublist_split 0 (i + 1) i l2) by lia.
		rewrite (sublist_single 0 i l2) by lia.
		rewrite app_assoc.
		reflexivity.
	}
	replace (n + (i + 1)) with (n + i + 1) by lia.
	split_pure_spatial.
	- cancel (IntArray.seg ret 0 (n + i + 1) ((l1 ++ sublist 0 i l2) ++ Znth i l2 0 :: nil)).
	  cancel (IntArray.undef_seg ret (n + i + 1) (n + m)).
	  cancel (IntArray.full a n l1).
	  cancel (IntArray.full b m l2).
	- split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_array_concat_return_wit_1_split_goal_1 : array_concat_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_array_concat_return_wit_1 : array_concat_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength b m l2).
  Intros_p Hlen.
  assert (i = m) by lia. subst i.
  rewrite sublist_self by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full ret 0 (n + m) (l1 ++ l2)).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  cancel.
Qed.

Lemma proof_of_array_swap_entail_wit_1_split_goal_1 : array_swap_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (sublist 0 0 l2) with (@nil Z).
  rewrite (sublist_self l1 n) by lia.
  reflexivity.
Qed.

Lemma proof_of_array_swap_entail_wit_1_split_goal_2 : array_swap_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change (sublist 0 0 l1) with (@nil Z).
  rewrite (sublist_self l2 n) by lia.
  reflexivity.
Qed.

Lemma proof_of_array_swap_entail_wit_1 : array_swap_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_array_swap_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_array_swap_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_array_swap_entail_wit_2_split_goal_1 : array_swap_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : Zlength (sublist 0 i l1) = i) by
    (rewrite Zlength_sublist by lia; lia).
  assert (Hy : Zlength (sublist 0 i l2) = i) by
    (rewrite Zlength_sublist by lia; lia).
  rewrite app_Znth2 by lia.
  rewrite Hy.
  replace (i - i) with 0 by lia.
  rewrite Znth_sublist by lia.
  replace (0 + i) with i by lia.
  rewrite (sublist_split i n (i + 1) l2) by lia.
  rewrite (sublist_single 0 i l2) by lia.
  rewrite replace_Znth_app_r by lia.
  rewrite replace_Znth_nothing by lia.
  rewrite Hx.
  replace (i - i) with 0 by lia.
  change (replace_Znth 0 (Znth i l1 0)
    (Znth i l2 0 :: sublist (i + 1) n l2))
    with (Znth i l1 0 :: sublist (i + 1) n l2).
  rewrite (sublist_split 0 (i + 1) i l1) by lia.
  rewrite (sublist_single 0 i l1) by lia.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma proof_of_array_swap_entail_wit_2_split_goal_2 : array_swap_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hx : Zlength (sublist 0 i l2) = i) by
    (rewrite Zlength_sublist by lia; lia).
  assert (Hy : Zlength (sublist 0 i l1) = i) by
    (rewrite Zlength_sublist by lia; lia).
  rewrite app_Znth2 by lia.
  rewrite Hy.
  replace (i - i) with 0 by lia.
  rewrite Znth_sublist by lia.
  replace (0 + i) with i by lia.
  rewrite (sublist_split i n (i + 1) l1) by lia.
  rewrite (sublist_single 0 i l1) by lia.
  rewrite replace_Znth_app_r by lia.
  rewrite replace_Znth_nothing by lia.
  rewrite Hx.
  replace (i - i) with 0 by lia.
  change (replace_Znth 0 (Znth i l2 0)
    (Znth i l1 0 :: sublist (i + 1) n l1))
    with (Znth i l2 0 :: sublist (i + 1) n l1).
  rewrite (sublist_split 0 (i + 1) i l2) by lia.
  rewrite (sublist_single 0 i l2) by lia.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma proof_of_array_swap_entail_wit_2 : array_swap_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_array_swap_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_array_swap_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_array_swap_return_wit_1_split_goal_1 : array_swap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  rewrite sublist_self by lia.
  unfold sublist. rewrite skipn_all2 by (rewrite length_firstn; lia).
  rewrite app_nil_r. reflexivity.
Qed.

Lemma proof_of_array_swap_return_wit_1_split_goal_2 : array_swap_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  rewrite sublist_self by lia.
  unfold sublist. rewrite skipn_all2 by (rewrite length_firstn; lia).
  rewrite app_nil_r. reflexivity.
Qed.

Lemma proof_of_array_swap_return_wit_1 : array_swap_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_array_swap_return_wit_1_split_goal_1.
  - Goal_apply proof_of_array_swap_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_array_vector_sum_entail_wit_1_split_goal_1 : array_vector_sum_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_array_vector_sum_entail_wit_1_split_goal_2 : array_vector_sum_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); try reflexivity.
Qed.

Lemma proof_of_array_vector_sum_entail_wit_1 : array_vector_sum_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_array_vector_sum_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_array_vector_sum_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_array_vector_sum_entail_wit_2_split_goal_1 : array_vector_sum_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k i) as [Hki | Hki].
  - rewrite app_Znth1 by lia.
    apply PreH9. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia.
    rewrite PreH6.
    replace (i - i) with 0 by lia.
    apply Znth0_cons.
Qed.

Lemma proof_of_array_vector_sum_entail_wit_2_split_goal_2 : array_vector_sum_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_array_vector_sum_entail_wit_2 : array_vector_sum_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_array_vector_sum_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_array_vector_sum_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_array_vector_sum_return_wit_1_split_goal_1 : array_vector_sum_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH9. lia.
Qed.

Lemma proof_of_array_vector_sum_return_wit_1 : array_vector_sum_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_vector_sum_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_pointwise_mul_entail_wit_1_split_goal_1 : pointwise_mul_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_pointwise_mul_entail_wit_1_split_goal_2 : pointwise_mul_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); try reflexivity.
Qed.

Lemma proof_of_pointwise_mul_entail_wit_1 : pointwise_mul_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_pointwise_mul_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_pointwise_mul_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_pointwise_mul_entail_wit_2_split_goal_1 : pointwise_mul_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_ge_dec k i) as [Hki | Hki].
  - rewrite app_Znth1 by lia.
    apply PreH9. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia.
    rewrite PreH6.
    replace (i - i) with 0 by lia.
    apply Znth0_cons.
Qed.

Lemma proof_of_pointwise_mul_entail_wit_2_split_goal_2 : pointwise_mul_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_pointwise_mul_entail_wit_2 : pointwise_mul_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_pointwise_mul_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_pointwise_mul_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_pointwise_mul_return_wit_1_split_goal_1 : pointwise_mul_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH9. lia.
Qed.

Lemma proof_of_pointwise_mul_return_wit_1 : pointwise_mul_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_pointwise_mul_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_array_max_entail_wit_2_1_split_goal_1 : array_max_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  exists i.
  split.
  - split; [lia | reflexivity].
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. lia.
    + assert (Hi : 0 < i) by lia.
      destruct (PreH9 Hi) as [k0 [[Hk0 Hv] Hmax]].
      pose proof (Hmax k ltac:(lia)).
      lia.
Qed.

Lemma proof_of_array_max_entail_wit_2_1 : array_max_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_max_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_array_max_entail_wit_2_2_split_goal_1 : array_max_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  assert (Hi : 0 < i).
  { destruct (Z.eq_dec i 0) as [Hi0 | Hi0]; [|lia].
    pose proof (PreH8 Hi0) as Hv0.
    pose proof (PreH7 i ltac:(lia)) as Hnonneg.
    lia. }
  destruct (PreH9 Hi) as [k0 [[Hk0 Hv] Hmax]].
  exists k0.
  split.
  - split; [lia | exact Hv].
  - intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. exact PreH1.
    + apply Hmax. lia.
Qed.

Lemma proof_of_array_max_entail_wit_2_2 : array_max_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_max_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_array_max_return_wit_1_split_goal_1 : array_max_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  apply PreH8. lia.
Qed.

Lemma proof_of_array_max_return_wit_1 : array_max_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_max_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_memset_entail_wit_1_split_goal_1 : memset_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
Qed.

Lemma proof_of_memset_entail_wit_1_split_goal_2 : memset_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
Qed.

Lemma proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_memset_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_memset_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_memset_entail_wit_2_split_goal_1 : memset_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  destruct (Z_lt_ge_dec k i).
  - rewrite app_Znth1 by lia.
    apply PreH7. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia.
    rewrite PreH6, Z.sub_diag.
    reflexivity.
Qed.

Lemma proof_of_memset_entail_wit_2_split_goal_2 : memset_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_memset_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_memset_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_memset_return_wit_1_split_goal_1 : memset_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH7. lia.
Qed.

Lemma proof_of_memset_return_wit_1 : memset_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memset_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_array_to_list_entail_wit_1_split_goal_1 : array_to_list_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || reflexivity).
  all: reflexivity.
Qed.

Lemma proof_of_array_to_list_entail_wit_1 : array_to_list_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_array_to_list_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_array_to_list_entail_wit_2_split_goal_1 : array_to_list_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_array_to_list_entail_wit_2_split_goal_2 : array_to_list_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_array_to_list_entail_wit_2_split_goal_spatial : array_to_list_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_array_to_list_entail_wit_2 : array_to_list_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists (Znth i l 0).
  split_pure_spatial.
  - rewrite PreH2.
    cancel (&(retval # struct "list" ->ₛ "data") # Int |-> Znth i l 0).
    cancel (&(retval # struct "list" ->ₛ "next") # Ptr |-> 0).
    sep_apply (sllseg_len1 tail v retval ltac:(unfold NULL; lia)).
    sep_apply (sllseg_sllseg head tail retval (sublist 0 (i - 1) l) (v :: nil)).
    assert (Hsubl : sublist 0 (i + 1 - 1) l = sublist 0 (i - 1) l ++ v :: nil).
    {
      subst v.
      assert (Hsingle : sublist (i - 1) i l = (Znth (i - 1) l 0 :: nil)%list).
      {
        replace i with ((i - 1) + 1) by lia.
        replace (((i - 1) + 1) - 1) with (i - 1) by lia.
        apply sublist_single. lia.
      }
      replace (i + 1 - 1) with i by lia.
      rewrite (sublist_split 0 i (i - 1) l) by lia.
      rewrite Hsingle. reflexivity.
    }
    rewrite <- Hsubl.
    cancel (sllseg head retval (sublist 0 (i + 1 - 1) l)).
    cancel (IntArray.full a n l).
  - split_pures; dump_pre_spatial; try lia.
    replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma proof_of_array_to_list_return_wit_1 : array_to_list_return_wit_1.
Proof.
	LLM_pre_process ltac:(int_auto).
	prop_apply IntArray.full_Zlength.
	Intros_p Hlen.
	assert (Hi : i = n) by lia.
	subst i.
	sep_apply (sllseg_len1 tail v 0).
	2: { easy. }
	sep_apply sllseg_0_sll.
	sep_apply (sllseg_sll head tail (sublist 0 (n - 1) l) (v :: nil)).
	replace (sublist 0 (n - 1) l ++ v :: nil) with l.
	2: {
	  subst v.
	  rewrite <- (sublist_self l n) at 1 by (pose proof (Zlength_correct l); lia).
	  rewrite (sublist_split 0 n (n - 1) l) by lia.
	  replace n with ((n - 1) + 1) in * by lia.
	  replace (n - 1 + 1 - 1) with (n - 1) by lia.
	  rewrite (sublist_single 0 (n - 1) l) by (pose proof (Zlength_correct l); lia).
	  reflexivity.
	}
	cancel (sll head l).
	cancel (IntArray.full a n l).
Qed.

Lemma proof_of_array_to_list_return_wit_2_split_goal_1 : array_to_list_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_array_to_list_return_wit_2 : array_to_list_return_wit_2.
Proof.
	LLM_pre_process ltac:(int_auto).
	prop_apply IntArray.full_Zlength.
	Intros_p Hlen.
	assert (Hlen0 : Zlength l = 0) by (pose proof (Zlength_correct l); lia).
	apply Zlength_nil_inv in Hlen0.
	subst l.
	simpl.
	split_pure_spatial.
	- cancel (IntArray.full a n nil).
	- dump_pre_spatial.
	  unfold NULL.
	  lia.
Qed.

