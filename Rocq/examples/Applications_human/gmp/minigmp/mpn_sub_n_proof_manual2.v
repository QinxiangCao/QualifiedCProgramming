From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_sub_n_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_sub_n_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_sub_n_proof_manual1.

Lemma proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_1 : mpn_sub_n_entail_wit_6_1_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  assert (Hcarry : unsigned_last_nbits (Znth i l_b 0 + cy) 32 = Znth i l_b 0 + cy).
  { apply unsigned_last_nbits_eq.
    pose proof (ulb_ge_cy_implies_no_overflow (Znth i l_b 0) cy Hb ltac:(lia) PreH2).
    change (2^32) with UINT_MOD in *. lia. }
  rewrite list_to_Z_concat_r by (try exact UINT_MOD_pos; lia).
  rewrite PreH10.
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_a i ltac:(lia) PreH11).
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_b i ltac:(lia) PreH12).
  rewrite Z.pow_add_r by lia. change (UINT_MOD ^ 1) with UINT_MOD.
  nia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_2 : mpn_sub_n_entail_wit_6_1_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  apply list_within_bound_app_single; [exact PreH13|].
  lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_3 : mpn_sub_n_entail_wit_6_1_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_1_non_alias : mpn_sub_n_entail_wit_6_1_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_1.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_2.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_1_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_1 : mpn_sub_n_entail_wit_6_2_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  assert (Hcarry : unsigned_last_nbits (Znth i l_b 0 + cy) 32 = Znth i l_b 0 + cy).
  { apply unsigned_last_nbits_eq.
    pose proof (ulb_ge_cy_implies_no_overflow (Znth i l_b 0) cy Hb ltac:(lia) PreH2).
    change (2^32) with UINT_MOD in *. lia. }
  assert (Hr : unsigned_last_nbits (Znth i l_a 0 - unsigned_last_nbits (Znth i l_b 0 + cy) 32) 32 = Znth i l_a 0 - unsigned_last_nbits (Znth i l_b 0 + cy) 32 + UINT_MOD).
  { unfold unsigned_last_nbits at 1. change (2^32) with UINT_MOD.
    symmetry. apply Z.mod_unique with (q := -1); [left; lia|ring]. }
  rewrite list_to_Z_concat_r by (try exact UINT_MOD_pos; lia).
  rewrite PreH10.
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_a i ltac:(lia) PreH11).
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_b i ltac:(lia) PreH12).
  rewrite Z.pow_add_r by lia. change (UINT_MOD ^ 1) with UINT_MOD.
  nia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_2 : mpn_sub_n_entail_wit_6_2_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  apply list_within_bound_app_single; [exact PreH13|].
  unfold unsigned_last_nbits at 1. change (2^32) with UINT_MOD.
  apply Z.mod_pos_bound. exact UINT_MOD_pos.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_3 : mpn_sub_n_entail_wit_6_2_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_2_non_alias : mpn_sub_n_entail_wit_6_2_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_1.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_2.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_2_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_1 : mpn_sub_n_entail_wit_6_3_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  assert (Hover : UINT_MOD <= Znth i l_b 0 + cy).
  { destruct (Z_lt_dec (Znth i l_b 0 + cy) UINT_MOD); [|lia].
    rewrite unsigned_last_nbits_eq in PreH2 by (change (2^32) with UINT_MOD; lia). lia. }
  assert (Hcarry : unsigned_last_nbits (Znth i l_b 0 + cy) 32 = Znth i l_b 0 + cy - UINT_MOD).
  { apply unsigned_last_nbits_overflow_32. change UINT_MOD with 4294967296 in *. lia. }
  rewrite list_to_Z_concat_r by (try exact UINT_MOD_pos; lia).
  rewrite PreH10.
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_a i ltac:(lia) PreH11).
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_b i ltac:(lia) PreH12).
  rewrite Z.pow_add_r by lia. change (UINT_MOD ^ 1) with UINT_MOD.
  nia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_2 : mpn_sub_n_entail_wit_6_3_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  apply list_within_bound_app_single; [exact PreH13|].
  lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_3 : mpn_sub_n_entail_wit_6_3_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_3_non_alias : mpn_sub_n_entail_wit_6_3_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_1.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_2.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_3_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_1 : mpn_sub_n_entail_wit_6_4_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  assert (Hover : UINT_MOD <= Znth i l_b 0 + cy).
  { destruct (Z_lt_dec (Znth i l_b 0 + cy) UINT_MOD); [|lia].
    rewrite unsigned_last_nbits_eq in PreH2 by (change (2^32) with UINT_MOD; lia). lia. }
  assert (Hcarry : unsigned_last_nbits (Znth i l_b 0 + cy) 32 = Znth i l_b 0 + cy - UINT_MOD).
  { apply unsigned_last_nbits_overflow_32. change UINT_MOD with 4294967296 in *. lia. }
  assert (Hr : unsigned_last_nbits (Znth i l_a 0 - unsigned_last_nbits (Znth i l_b 0 + cy) 32) 32 = Znth i l_a 0 - unsigned_last_nbits (Znth i l_b 0 + cy) 32 + UINT_MOD).
  { unfold unsigned_last_nbits at 1. change (2^32) with UINT_MOD.
    symmetry. apply Z.mod_unique with (q := -1); [left; lia|ring]. }
  rewrite list_to_Z_concat_r by (try exact UINT_MOD_pos; lia).
  rewrite PreH10.
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_a i ltac:(lia) PreH11).
  rewrite (list_to_Z_list_append UINT_MOD UINT_MOD_pos l_b i ltac:(lia) PreH12).
  rewrite Z.pow_add_r by lia. change (UINT_MOD ^ 1) with UINT_MOD.
  nia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_2 : mpn_sub_n_entail_wit_6_4_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (list_within_bound_Znth_bound UINT_MOD l_a i ltac:(lia) PreH11) as Ha.
  pose proof (list_within_bound_Znth_bound UINT_MOD l_b i ltac:(lia) PreH12) as Hb.
  pose proof (Z.mod_pos_bound (Znth i l_b 0 + cy) UINT_MOD UINT_MOD_pos) as Ht.
  change (0 <= unsigned_last_nbits (Znth i l_b 0 + cy) 32 < UINT_MOD) in Ht.
  apply list_within_bound_app_single; [exact PreH13|].
  unfold unsigned_last_nbits at 1. change (2^32) with UINT_MOD.
  apply Z.mod_pos_bound. exact UINT_MOD_pos.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_3 : mpn_sub_n_entail_wit_6_4_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_mpn_sub_n_entail_wit_6_4_non_alias : mpn_sub_n_entail_wit_6_4_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_1.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_2.
  - Goal_apply proof_of_mpn_sub_n_entail_wit_6_4_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_sub_n_return_wit_1_rp_eq_bp : mpn_sub_n_return_wit_1_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  replace i with n in * by lia.
  rewrite sublist_self in PreH9 by lia.
  rewrite sublist_self in PreH10 by lia.
  rewrite PreH16, Zsublist_nil by lia.
  rewrite UIntArray.seg_empty.
  Intros_p Hempty.
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 n l_r).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (n - 0) with n by lia.
  Exists val_r.
  unfold mpd_store_Z, mpd_store_list.
  Exists l_a l_r.
  rewrite ?PreH15, ?PreH17, ?PreH16.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try tauto; lia.
Qed.


Lemma proof_of_mpn_sub_n_return_wit_2_rp_eq_ap : mpn_sub_n_return_wit_2_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  replace i with n in * by lia.
  rewrite sublist_self in PreH9 by lia.
  rewrite sublist_self in PreH10 by lia.
  rewrite PreH16, Zsublist_nil by lia.
  rewrite UIntArray.seg_empty.
  Intros_p Hempty.
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 n l_r).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (n - 0) with n by lia.
  Exists val_r.
  unfold mpd_store_Z, mpd_store_list.
  Exists l_r l_b.
  rewrite ?PreH15, ?PreH17, ?PreH16.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try tauto; lia.
Qed.

Lemma proof_of_mpn_sub_n_return_wit_3_non_alias : mpn_sub_n_return_wit_3_non_alias.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  replace i with n in * by lia.
  rewrite !sublist_self in PreH14 by lia.
  rewrite UIntArray.undef_seg_empty.
  sep_apply_l_atomic (UIntArray.seg_to_full rp 0 n data_rp_partial).
  replace (rp + 0 * sizeof(UINT)) with rp by lia.
  replace (n - 0) with n by lia.
  Exists (list_to_Z UINT_MOD data_rp_partial).
  unfold mpd_store_Z, mpd_store_list.
  Exists l_a l_b data_rp_partial.
  rewrite PreH6, PreH7, PreH8.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try tauto; lia.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_1 : mpn_sub_n_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros la lb.
  Exists la lb.
  replace (Zlength la) with n by lia.
  replace (Zlength lb) with n by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_2 : mpn_sub_n_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros la lb.
  Exists la lb.
  replace (Zlength la) with n by lia.
  replace (Zlength lb) with n by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_3 : mpn_sub_n_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros la lb.
  Exists la lb.
  replace (Zlength la) with n by lia.
  replace (Zlength lb) with n by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_4_split_goal_spatial : mpn_sub_n_which_implies_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (UIntArray.full_Zlength ap n l_a).
  Intros_p Hlen.
  rewrite sublist_self by reflexivity.
  rewrite Hlen.
  apply UIntArray.full_to_seg.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_4 : mpn_sub_n_which_implies_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_sub_n_which_implies_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_5_split_goal_spatial : mpn_sub_n_which_implies_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (UIntArray.full_Zlength bp n l_b).
  Intros_p Hlen.
  rewrite sublist_self by lia.
  rewrite PreH3.
  apply UIntArray.full_to_seg.
Qed.

Lemma proof_of_mpn_sub_n_which_implies_wit_5 : mpn_sub_n_which_implies_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_sub_n_which_implies_wit_5_split_goal_spatial.
Qed.
