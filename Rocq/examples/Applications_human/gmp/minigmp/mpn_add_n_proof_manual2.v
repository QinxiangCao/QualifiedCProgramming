From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_n_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_n_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpn_add_n_proof_manual1.

Lemma proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_1 : mpn_add_n_entail_wit_6_1_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hout_range: 0 <= out < UINT_MOD).
  { subst out. unfold UINT_MOD in *. lia. }
  assert (Ha_range: 0 <= Znth i l_a 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  assert (Hb_range: 0 <= Znth i l_b 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32
    ltac:(lia)) as Hinner_range.
  assert (Hmod_gt0: 0 < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hval_app:
    list_to_Z UINT_MOD (l_r ++ out :: nil) =
    val_r + out * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat_r UINT_MOD Hmod_gt0 l_r out Hout_range).
    rewrite PreH10, PreH12; ring.
  }
  assert (Ha_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_a) =
    val_a_prefix + Znth i l_a 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_a i).
    - rewrite PreH8; ring.
    - lia.
    - exact PreH18.
  }
  assert (Hb_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_b) =
    val_b_prefix + Znth i l_b 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_b i).
    - rewrite PreH9; ring.
    - lia.
    - exact PreH19.
  }
  rewrite Hval_app, Ha_sub, Hb_sub.
  subst out.
  unfold UINT_MOD in *.
  rewrite Z.pow_add_r by lia.
  replace (4294967296 ^ 1) with 4294967296 by reflexivity.
  unfold unsigned_last_nbits in *.
  replace (2 ^ 32) with 4294967296 in * by reflexivity.
  pose proof (Z_mod_add_uncarry (Znth i l_a 0) cy 4294967296
    ltac:(lia) ltac:(lia) ltac:(lia) PreH2) as Hinner_sum.
  pose proof (Z_mod_add_uncarry ((Znth i l_a 0 + cy) mod 4294967296)
    (Znth i l_b 0) 4294967296 ltac:(lia) ltac:(lia) ltac:(lia) PreH1)
    as Houter_sum.
  lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_2 : mpn_add_n_entail_wit_6_1_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12; lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_3 : mpn_add_n_entail_wit_6_1_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hsingle: list_within_bound UINT_MOD
    (unsigned_last_nbits
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  apply list_within_bound_concat; try exact PreH11; exact Hsingle.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_1_non_alias : mpn_add_n_entail_wit_6_1_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_1_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_1 : mpn_add_n_entail_wit_6_2_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hout_range: 0 <= out < UINT_MOD).
  { subst out. unfold UINT_MOD in *. lia. }
  assert (Ha_range: 0 <= Znth i l_a 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  assert (Hb_range: 0 <= Znth i l_b 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32
    ltac:(lia)) as Hinner_range.
  assert (Hmod_gt0: 0 < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hval_app:
    list_to_Z UINT_MOD (l_r ++ out :: nil) =
    val_r + out * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat_r UINT_MOD Hmod_gt0 l_r out Hout_range).
    rewrite PreH10, PreH12; ring.
  }
  assert (Ha_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_a) =
    val_a_prefix + Znth i l_a 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_a i).
    - rewrite PreH8; ring.
    - lia.
    - exact PreH18.
  }
  assert (Hb_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_b) =
    val_b_prefix + Znth i l_b 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_b i).
    - rewrite PreH9; ring.
    - lia.
    - exact PreH19.
  }
  rewrite Hval_app, Ha_sub, Hb_sub.
  subst out.
  unfold UINT_MOD in *.
  rewrite Z.pow_add_r by lia.
  replace (4294967296 ^ 1) with 4294967296 by reflexivity.
  unfold unsigned_last_nbits in *.
  replace (2 ^ 32) with 4294967296 in * by reflexivity.
  pose proof (Z_mod_add_uncarry (Znth i l_a 0) cy 4294967296
    ltac:(lia) ltac:(lia) ltac:(lia) PreH2) as Hinner_sum.
  pose proof (Z_mod_add_carry ((Znth i l_a 0 + cy) mod 4294967296)
    (Znth i l_b 0) 4294967296 ltac:(lia) ltac:(lia) ltac:(lia) PreH1)
    as Houter_sum.
  lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_2 : mpn_add_n_entail_wit_6_2_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12; lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_3 : mpn_add_n_entail_wit_6_2_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hsingle: list_within_bound UINT_MOD
    (unsigned_last_nbits
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  apply list_within_bound_concat; try exact PreH11; exact Hsingle.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_2_non_alias : mpn_add_n_entail_wit_6_2_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_2_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_1 : mpn_add_n_entail_wit_6_3_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hout_range: 0 <= out < UINT_MOD).
  { subst out. unfold UINT_MOD in *. lia. }
  assert (Ha_range: 0 <= Znth i l_a 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  assert (Hb_range: 0 <= Znth i l_b 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32
    ltac:(lia)) as Hinner_range.
  assert (Hmod_gt0: 0 < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hval_app:
    list_to_Z UINT_MOD (l_r ++ out :: nil) =
    val_r + out * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat_r UINT_MOD Hmod_gt0 l_r out Hout_range).
    rewrite PreH10, PreH12; ring.
  }
  assert (Ha_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_a) =
    val_a_prefix + Znth i l_a 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_a i).
    - rewrite PreH8; ring.
    - lia.
    - exact PreH18.
  }
  assert (Hb_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_b) =
    val_b_prefix + Znth i l_b 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_b i).
    - rewrite PreH9; ring.
    - lia.
    - exact PreH19.
  }
  rewrite Hval_app, Ha_sub, Hb_sub.
  subst out.
  unfold UINT_MOD in *.
  rewrite Z.pow_add_r by lia.
  replace (4294967296 ^ 1) with 4294967296 by reflexivity.
  unfold unsigned_last_nbits in *.
  replace (2 ^ 32) with 4294967296 in * by reflexivity.
  pose proof (Z_mod_add_carry (Znth i l_a 0) cy 4294967296
    ltac:(lia) ltac:(lia) ltac:(lia) PreH2) as Hinner_sum.
  pose proof (Z_mod_add_uncarry ((Znth i l_a 0 + cy) mod 4294967296)
    (Znth i l_b 0) 4294967296 ltac:(lia) ltac:(lia) ltac:(lia) PreH1)
    as Houter_sum.
  lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_2 : mpn_add_n_entail_wit_6_3_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12; lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_3 : mpn_add_n_entail_wit_6_3_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hsingle: list_within_bound UINT_MOD
    (unsigned_last_nbits
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  apply list_within_bound_concat; try exact PreH11; exact Hsingle.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_3_non_alias : mpn_add_n_entail_wit_6_3_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_3_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_1 : mpn_add_n_entail_wit_6_4_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (HOut_range: 0 <= out < UINT_MOD).
  { subst out. unfold UINT_MOD in *. lia. }
  assert (Ha_range: 0 <= Znth i l_a 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  assert (Hb_range: 0 <= Znth i l_b 0 < UINT_MOD).
  { apply list_within_bound_Znth; try lia; try tauto. }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32
    ltac:(lia)) as Hinner_range.
  assert (Hmod_gt0: 0 < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hval_app:
    list_to_Z UINT_MOD (l_r ++ out :: nil) =
    val_r + out * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat_r UINT_MOD Hmod_gt0 l_r out HOut_range).
    rewrite PreH10, PreH12; ring.
  }
  assert (Ha_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_a) =
    val_a_prefix + Znth i l_a 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_a i).
    - rewrite PreH8; ring.
    - lia.
    - exact PreH18.
  }
  assert (Hb_sub:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l_b) =
    val_b_prefix + Znth i l_b 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD Hmod_gt0 l_b i).
    - rewrite PreH9; ring.
    - lia.
    - exact PreH19.
  }
  rewrite Hval_app, Ha_sub, Hb_sub.
  subst out.
  unfold UINT_MOD in *.
  rewrite Z.pow_add_r by lia.
  replace (4294967296 ^ 1) with 4294967296 by reflexivity.
  unfold unsigned_last_nbits in *.
  replace (2 ^ 32) with 4294967296 in * by reflexivity.
  pose proof (Z_mod_add_carry (Znth i l_a 0) cy 4294967296
    ltac:(lia) ltac:(lia) ltac:(lia) PreH2) as Hinner_sum.
  pose proof (Z_mod_add_carry ((Znth i l_a 0 + cy) mod 4294967296)
    (Znth i l_b 0) 4294967296 ltac:(lia) ltac:(lia) ltac:(lia) PreH1)
    as Houter_sum.
  lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_2 : mpn_add_n_entail_wit_6_4_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12; lia.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_3 : mpn_add_n_entail_wit_6_4_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32
    ltac:(lia)) as Houter_range.
  assert (Hsingle: list_within_bound UINT_MOD
    (unsigned_last_nbits
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  apply list_within_bound_concat; try exact PreH11; exact Hsingle.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_6_4_non_alias : mpn_add_n_entail_wit_6_4_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_n_entail_wit_6_4_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_n_return_wit_1_rp_eq_bp : mpn_add_n_return_wit_1_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = n) by lia.
  subst i.
  try rewrite (sublist_self l_a n) in PreH8 by lia.
  try rewrite (sublist_self l_b n) in PreH9 by lia.
  try rewrite PreH21 in PreH8.
  try rewrite PreH22 in PreH9.
  assert (Ha_prefix: val_a_prefix = val_a).
  {
    rewrite <- PreH8.
    rewrite (sublist_self l_a (Zlength l_r)) by lia.
    exact PreH21.
  }
  assert (Hb_prefix: val_b_prefix = val_b).
  {
    rewrite <- PreH9.
    rewrite (sublist_self l_b (Zlength l_r)) by lia.
    exact PreH22.
  }
  assert (Hval: val_r + cy * UINT_MOD ^ n = val_a + val_b).
  {
    rewrite <- H.
    rewrite PreH17.
    rewrite Ha_prefix, Hb_prefix.
    reflexivity.
  }
  unfold mpd_store_Z, mpd_store_list.
  Exists val_r.
  rewrite Zsublist_nil by lia.
  replace (Zlength l_r) with n by lia.
  replace (Zlength l_a) with n by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 n n l_r (@nil Z)).
  - rewrite app_nil_r.
    sep_apply (UIntArray.seg_to_full rp 0 n l_r).
    replace (rp + 0 * sizeof(UINT)) with rp by lia.
    replace (n - 0) with n by lia.
    Exists l_a l_r.
    replace (Zlength l_r) with n by lia.
    replace (Zlength l_a) with n by lia.
    split_pure_spatial.
    + cancel.
    + repeat split_pures; dump_pre_spatial; try assumption; try lia.
      * split; assumption.
      * split; assumption.
  - lia.
Qed.


Lemma proof_of_mpn_add_n_return_wit_2_rp_eq_ap : mpn_add_n_return_wit_2_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = n) by lia.
  subst i.
  try rewrite (sublist_self l_a n) in PreH8 by lia.
  try rewrite (sublist_self l_b n) in PreH9 by lia.
  try rewrite PreH21 in PreH8.
  try rewrite PreH22 in PreH9.
  assert (Ha_prefix: val_a_prefix = val_a).
  {
    rewrite <- PreH8.
    rewrite (sublist_self l_a (Zlength l_r)) by lia.
    exact PreH21.
  }
  assert (Hb_prefix: val_b_prefix = val_b).
  {
    rewrite <- PreH9.
    rewrite (sublist_self l_b (Zlength l_r)) by lia.
    exact PreH22.
  }
  assert (Hval: val_r + cy * UINT_MOD ^ n = val_a + val_b).
  {
    rewrite <- H.
    rewrite PreH17.
    rewrite Ha_prefix, Hb_prefix.
    reflexivity.
  }
  unfold mpd_store_Z, mpd_store_list.
  Exists val_r.
  rewrite Zsublist_nil by lia.
  replace (Zlength l_r) with n by lia.
  replace (Zlength l_a) with n by lia.
  sep_apply (UIntArray.seg_merge_to_seg rp 0 n n l_r (@nil Z)).
  - rewrite app_nil_r.
    sep_apply (UIntArray.seg_to_full rp 0 n l_r).
    replace (rp + 0 * sizeof(UINT)) with rp by lia.
    replace (n - 0) with n by lia.
    Exists l_r l_b.
    replace (Zlength l_r) with n by lia.
    replace (Zlength l_b) with n by lia.
    split_pure_spatial.
    + cancel.
    + repeat split_pures; dump_pre_spatial; try assumption; try lia.
      * split; assumption.
      * split; assumption.
  - lia.
Qed.


Lemma proof_of_mpn_add_n_return_wit_3_non_alias : mpn_add_n_return_wit_3_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hdone : i = n) by lia. subst i.
  assert (Hmain:
    val_r + cy * UINT_MOD ^ n = val_a + val_b).
  {
    rewrite Hdone in PreH11.
    rewrite sublist_self in PreH6 by lia.
    rewrite sublist_self in PreH7 by lia.
    try rewrite PreH8 in *.
    try rewrite PreH12 in *.
    try rewrite PreH13 in *.
    lia.
  }
  unfold mpd_store_Z , mpd_store_list.
  rewrite Hdone.
  rewrite UIntArray.undef_seg_empty.
  rewrite sublist_self in PreH6 by lia.
  rewrite sublist_self in PreH7 by lia.
  Exists val_r.
  Exists l_a l_b l_r.
  try rewrite PreH8.
  try rewrite PreH12.
  try rewrite PreH13.
  try rewrite Hdone.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    + split; assumption.
    + split; assumption.
    + split; [reflexivity | assumption].
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_1 : mpn_add_n_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l1 l2.
  Exists l1 l2.
  rewrite <- H0, <- H2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_2 : mpn_add_n_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l1 l2.
  Exists l1 l2.
  rewrite <- H0, <- H2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_3 : mpn_add_n_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l1 l2.
  Exists l1 l2.
  rewrite <- H0, <- H2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_4_split_goal_spatial : mpn_add_n_which_implies_wit_4_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (UIntArray.full_Zlength ap n l_a).
  Intros_p Hlen.
  sep_apply_l_atomic (UIntArray.full_split_to_seg ap 0 n l_a).
  - dump_pre_spatial; lia.
  - rewrite Zsublist_nil by lia.
    replace n with (Zlength l_a) by lia.
    rewrite (sublist_self l_a (Zlength l_a)) by lia.
    sep_apply_l_atomic
      (UIntArray.seg_merge_to_seg ap 0 0 (Zlength l_a) (@nil Z) l_a).
    + dump_pre_spatial; lia.
    + simpl.
      cancel.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_4 : mpn_add_n_which_implies_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_add_n_which_implies_wit_4_split_goal_spatial.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_5_split_goal_spatial : mpn_add_n_which_implies_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (UIntArray.full_Zlength bp n l_b).
  Intros_p Hlen.
  sep_apply_l_atomic (UIntArray.full_split_to_seg bp 0 n l_b).
  - dump_pre_spatial; lia.
  - rewrite Zsublist_nil by lia.
    replace n with (Zlength l_a) by lia.
    rewrite (sublist_self l_b (Zlength l_a)) by lia.
    sep_apply_l_atomic
      (UIntArray.seg_merge_to_seg bp 0 0 (Zlength l_a) (@nil Z) l_b).
    + dump_pre_spatial; lia.
    + simpl.
      cancel.
Qed.

Lemma proof_of_mpn_add_n_which_implies_wit_5 : mpn_add_n_which_implies_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_add_n_which_implies_wit_5_split_goal_spatial.
Qed.
