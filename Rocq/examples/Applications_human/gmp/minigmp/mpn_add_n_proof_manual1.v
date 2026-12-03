From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_n_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_n_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_1 : mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_2 : mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_3 : mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_1_rp_eq_bp : mpn_add_n_entail_wit_1_rp_eq_bp.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_1.
  - Goal_apply proof_of_mpn_add_n_entail_wit_1_rp_eq_bp_split_goal_2.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_1 : mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_2 : mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_3 : mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_2_rp_eq_ap : mpn_add_n_entail_wit_2_rp_eq_ap.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_1.
  - Goal_apply proof_of_mpn_add_n_entail_wit_2_rp_eq_ap_split_goal_2.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_3_non_alias_split_goal_1 : mpn_add_n_entail_wit_3_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_3_non_alias_split_goal_2 : mpn_add_n_entail_wit_3_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_3_non_alias_split_goal_3 : mpn_add_n_entail_wit_3_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_add_n_entail_wit_3_non_alias : mpn_add_n_entail_wit_3_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_n_entail_wit_3_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_n_entail_wit_3_non_alias_split_goal_2.
Qed.

Lemma proof_of_mpn_add_n_entail_wit_4_1_rp_eq_bp : mpn_add_n_entail_wit_4_1_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hb_sub: Znth (i - i) (sublist i (Zlength l_a) l_b) 0 = Znth i l_b 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Hb_sub in *.
  Exists (l_r ++ unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 * 4294967296 ^ Zlength l_r).
  pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  assert (list_within_bound UINT_MOD (unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  assert (0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
    unfold UINT_MOD in *. lia.
  }
  assert (0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
  }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32) as Hinner_range.
  assert (Hinner:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 = Znth i l_a 0 + cy).
  {
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with 4294967296 in *.
    symmetry.
    apply Z_mod_add_uncarry; unfold UINT_MOD in *; lia.
  }
  assert (Houter:
    unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 =
    Znth i l_a 0 + cy + Znth i l_b 0).
  {
    rewrite Hinner.
    rewrite Hinner in PreH1.
    pose proof (Hinner_range ltac:(lia)) as Hinner_bound.
    rewrite Hinner in Hinner_bound.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with 4294967296 in *.
    symmetry.
    replace (Znth i l_a 0 + cy + Znth i l_b 0)
      with ((Znth i l_a 0 + cy) + Znth i l_b 0) by ring.
    assert (Houter_a_range: 0 <= Znth i l_a 0 + cy < 4294967296) by lia.
    assert (Houter_b_range: 0 <= Znth i l_b 0 < 4294967296) by (unfold UINT_MOD in *; lia).
    assert (Houter_cond:
      ((Znth i l_a 0 + cy) + Znth i l_b 0) mod 4294967296 >= Znth i l_b 0).
    {
      replace ((Znth i l_a 0 + cy) + Znth i l_b 0)
        with (Znth i l_a 0 + cy + Znth i l_b 0) by ring.
      exact PreH1.
    }
    pose proof (Z_mod_add_uncarry (Znth i l_a 0 + cy) (Znth i l_b 0) 4294967296
      ltac:(lia) Houter_a_range Houter_b_range Houter_cond) as Huncarry.
    exact Huncarry.
  }
  rewrite Houter in *.
  assert (Hreplace_tail:
    replace_Znth (i - i) (Znth i l_a 0 + cy + Znth i l_b 0)
      (sublist i (Zlength l_a) l_b) =
    (Znth i l_a 0 + cy + Znth i l_b 0) ::
    sublist (i + 1) (Zlength l_a) l_b).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      ((Znth i l_a 0 + cy + Znth i l_b 0) ::
       sublist (i + 1) (Zlength l_a) l_b)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i =
      Zlength ((Znth i l_a 0 + cy + Znth i l_b 0) ::
        sublist (i + 1) (Zlength l_a) l_b)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r
      ((Znth i l_a 0 + cy + Znth i l_b 0) :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_4_2_rp_eq_bp : mpn_add_n_entail_wit_4_2_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hb_sub: Znth (i - i) (sublist i (Zlength l_a) l_b) 0 = Znth i l_b 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Hb_sub in *.
  set (out := unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  assert (list_within_bound UINT_MOD (out :: nil)).
  { subst out. simpl. unfold UINT_MOD in *. lia. }
  assert (0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
    unfold UINT_MOD in *. lia.
  }
  assert (0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
  }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32) as Hinner_range.
  assert (Hfirst:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 = Znth i l_a 0 + cy).
  {
    unfold unsigned_last_nbits in Hinner_range, PreH2 |- *.
    change (2 ^ 32) with UINT_MOD in Hinner_range.
    change (2 ^ 32) with UINT_MOD in PreH2.
    symmetry.
    change (2 ^ 32) with UINT_MOD.
    pose proof (Z_mod_add_uncarry (Znth i l_a 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)) as Huncarry.
    exact Huncarry.
  }
  assert (Hfinal:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0 = out + UINT_MOD).
  {
    assert (Hlow_bound:
      0 <= unsigned_last_nbits (Znth i l_a 0 + cy) 32 < UINT_MOD).
    {
      pose proof (Hinner_range ltac:(lia)) as Hlow.
      change (2 ^ 32) with UINT_MOD in Hlow.
      exact Hlow.
    }
    assert (Houter_cond:
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) mod UINT_MOD < Znth i l_b 0).
    {
      unfold unsigned_last_nbits in PreH1 |- *.
      change (2 ^ 32) with UINT_MOD in PreH1.
      change (2 ^ 32) with UINT_MOD.
      exact PreH1.
    }
    subst out.
    unfold unsigned_last_nbits in |- *.
    change (2 ^ 32) with UINT_MOD.
    pose proof (Z_mod_add_carry (unsigned_last_nbits (Znth i l_a 0 + cy) 32)
      (Znth i l_b 0) UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)
      Houter_cond) as Hcarry.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_b) =
    out :: sublist (i + 1) (Zlength l_a) l_b).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_b)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_b)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      unfold UINT_MOD in Hfirst, Hfinal.
      nia.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_4_3_rp_eq_bp : mpn_add_n_entail_wit_4_3_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hb_sub: Znth (i - i) (sublist i (Zlength l_a) l_b) 0 = Znth i l_b 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Hb_sub in *.
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  assert (Ha_bound: 0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
    unfold UINT_MOD in *; lia.
  }
  assert (Hb_bound: 0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
  }
  assert (Hcy_bound: 0 <= cy < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hout_bound: 0 <= out < UINT_MOD).
  {
    subst out.
    change UINT_MOD with (2 ^ 32).
    apply unsigned_Lastnbits_range; lia.
  }
  assert (list_within_bound UINT_MOD (out :: nil)).
  { simpl; tauto. }
  assert (Hsum:
    Znth i l_a 0 + Znth i l_b 0 + cy = out + UINT_MOD).
  {
    change ((Znth i l_a 0 + cy) mod UINT_MOD < cy) in PreH2.
    change
      (((Znth i l_a 0 + cy) mod UINT_MOD + Znth i l_b 0) mod UINT_MOD
        >= Znth i l_b 0) in PreH1.
    pose proof (Z_mod_3add_carry10
      (Znth i l_a 0) (Znth i l_b 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      Ha_bound Hb_bound Hcy_bound PreH2 PreH1) as Hcarry.
    subst out.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_b) =
    out :: sublist (i + 1) (Zlength l_a) l_b).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_b)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_b)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_4_4_rp_eq_bp : mpn_add_n_entail_wit_4_4_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hb_sub: Znth (i - i) (sublist i (Zlength l_a) l_b) 0 = Znth i l_b 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Hb_sub in *.
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  assert (Ha_bound: 0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
    unfold UINT_MOD in *; lia.
  }
  assert (Hb_bound: 0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
  }
  assert (Hcy_bound: 0 <= cy < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hout_bound: 0 <= out < UINT_MOD).
  {
    subst out.
    change UINT_MOD with (2 ^ 32).
    apply unsigned_Lastnbits_range; lia.
  }
  assert (list_within_bound UINT_MOD (out :: nil)).
  { simpl; tauto. }
  assert (Hsum:
    Znth i l_a 0 + Znth i l_b 0 + cy = out + UINT_MOD * 2).
  {
    change ((Znth i l_a 0 + cy) mod UINT_MOD < cy) in PreH2.
    change
      (((Znth i l_a 0 + cy) mod UINT_MOD + Znth i l_b 0) mod UINT_MOD
        < Znth i l_b 0) in PreH1.
    pose proof (Z_mod_3add_carry11
      (Znth i l_a 0) (Znth i l_b 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      Ha_bound Hb_bound Hcy_bound PreH2 PreH1) as Hcarry.
    subst out.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_b) =
    out :: sublist (i + 1) (Zlength l_a) l_b).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_b)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_b)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.



Lemma proof_of_mpn_add_n_entail_wit_5_1_rp_eq_ap : mpn_add_n_entail_wit_5_1_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Ha_sub: Znth (i - i) (sublist i (Zlength l_a) l_a) 0 = Znth i l_a 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Ha_sub in *.
  Exists (l_r ++ unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 * 4294967296 ^ Zlength l_r).
  pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  assert (list_within_bound UINT_MOD (unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 :: nil)).
  { simpl. unfold UINT_MOD in *. lia. }
  assert (0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
    unfold UINT_MOD in *. lia.
  }
  assert (0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
  }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32) as Hinner_range.
  assert (Hinner:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 = Znth i l_a 0 + cy).
  {
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with 4294967296 in *.
    symmetry.
    apply Z_mod_add_uncarry; unfold UINT_MOD in *; lia.
  }
  assert (Houter:
    unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32 =
    Znth i l_a 0 + cy + Znth i l_b 0).
  {
    rewrite Hinner.
    rewrite Hinner in PreH1.
    pose proof (Hinner_range ltac:(lia)) as Hinner_bound.
    rewrite Hinner in Hinner_bound.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with 4294967296 in *.
    symmetry.
    replace (Znth i l_a 0 + cy + Znth i l_b 0)
      with ((Znth i l_a 0 + cy) + Znth i l_b 0) by ring.
    assert (Houter_a_range: 0 <= Znth i l_a 0 + cy < 4294967296) by lia.
    assert (Houter_b_range: 0 <= Znth i l_b 0 < 4294967296) by (unfold UINT_MOD in *; lia).
    assert (Houter_cond:
      ((Znth i l_a 0 + cy) + Znth i l_b 0) mod 4294967296 >= Znth i l_b 0).
    {
      replace ((Znth i l_a 0 + cy) + Znth i l_b 0)
        with (Znth i l_a 0 + cy + Znth i l_b 0) by ring.
      exact PreH1.
    }
    pose proof (Z_mod_add_uncarry (Znth i l_a 0 + cy) (Znth i l_b 0) 4294967296
      ltac:(lia) Houter_a_range Houter_b_range Houter_cond) as Huncarry.
    exact Huncarry.
  }
  rewrite Houter in *.
  assert (Hreplace_tail:
    replace_Znth (i - i) (Znth i l_a 0 + cy + Znth i l_b 0)
      (sublist i (Zlength l_a) l_a) =
    (Znth i l_a 0 + cy + Znth i l_b 0) ::
    sublist (i + 1) (Zlength l_a) l_a).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      ((Znth i l_a 0 + cy + Znth i l_b 0) ::
       sublist (i + 1) (Zlength l_a) l_a)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i =
      Zlength ((Znth i l_a 0 + cy + Znth i l_b 0) ::
        sublist (i + 1) (Zlength l_a) l_a)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r
      ((Znth i l_a 0 + cy + Znth i l_b 0) :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_5_2_rp_eq_ap : mpn_add_n_entail_wit_5_2_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Ha_sub: Znth (i - i) (sublist i (Zlength l_a) l_a) 0 = Znth i l_a 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Ha_sub in *.
  set (out := unsigned_last_nbits (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  pose proof (unsigned_Lastnbits_range (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  assert (list_within_bound UINT_MOD (out :: nil)).
  { subst out. simpl. unfold UINT_MOD in *. lia. }
  assert (0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
    unfold UINT_MOD in *. lia.
  }
  assert (0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth ; try lia ; try tauto.
  }
  pose proof (unsigned_Lastnbits_range (Znth i l_a 0 + cy) 32) as Hinner_range.
  assert (Hfirst:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 = Znth i l_a 0 + cy).
  {
    unfold unsigned_last_nbits in Hinner_range, PreH2 |- *.
    change (2 ^ 32) with UINT_MOD in Hinner_range.
    change (2 ^ 32) with UINT_MOD in PreH2.
    symmetry.
    change (2 ^ 32) with UINT_MOD.
    pose proof (Z_mod_add_uncarry (Znth i l_a 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)) as Huncarry.
    exact Huncarry.
  }
  assert (Hfinal:
    unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0 = out + UINT_MOD).
  {
    assert (Hlow_bound:
      0 <= unsigned_last_nbits (Znth i l_a 0 + cy) 32 < UINT_MOD).
    {
      pose proof (Hinner_range ltac:(lia)) as Hlow.
      change (2 ^ 32) with UINT_MOD in Hlow.
      exact Hlow.
    }
    assert (Houter_cond:
      (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) mod UINT_MOD < Znth i l_b 0).
    {
      unfold unsigned_last_nbits in PreH1 |- *.
      change (2 ^ 32) with UINT_MOD in PreH1.
      change (2 ^ 32) with UINT_MOD.
      exact PreH1.
    }
    subst out.
    unfold unsigned_last_nbits in |- *.
    change (2 ^ 32) with UINT_MOD.
    pose proof (Z_mod_add_carry (unsigned_last_nbits (Znth i l_a 0 + cy) 32)
      (Znth i l_b 0) UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      ltac:(unfold UINT_MOD in *; lia)
      ltac:(unfold UINT_MOD in *; lia)
      Houter_cond) as Hcarry.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_a) =
    out :: sublist (i + 1) (Zlength l_a) l_a).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_a)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_a)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      unfold UINT_MOD in Hfirst, Hfinal.
      nia.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_5_3_rp_eq_ap : mpn_add_n_entail_wit_5_3_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Ha_sub: Znth (i - i) (sublist i (Zlength l_a) l_a) 0 = Znth i l_a 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Ha_sub in *.
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  assert (Ha_bound: 0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
    unfold UINT_MOD in *; lia.
  }
  assert (Hb_bound: 0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
  }
  assert (Hcy_bound: 0 <= cy < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hout_bound: 0 <= out < UINT_MOD).
  {
    subst out.
    change UINT_MOD with (2 ^ 32).
    apply unsigned_Lastnbits_range; lia.
  }
  assert (list_within_bound UINT_MOD (out :: nil)).
  { simpl; tauto. }
  assert (Hsum:
    Znth i l_a 0 + Znth i l_b 0 + cy = out + UINT_MOD).
  {
    change ((Znth i l_a 0 + cy) mod UINT_MOD < cy) in PreH2.
    change
      (((Znth i l_a 0 + cy) mod UINT_MOD + Znth i l_b 0) mod UINT_MOD
        >= Znth i l_b 0) in PreH1.
    pose proof (Z_mod_3add_carry10
      (Znth i l_a 0) (Znth i l_b 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      Ha_bound Hb_bound Hcy_bound PreH2 PreH1) as Hcarry.
    subst out.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_a) =
    out :: sublist (i + 1) (Zlength l_a) l_a).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_a)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_a)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.


Lemma proof_of_mpn_add_n_entail_wit_5_4_rp_eq_ap : mpn_add_n_entail_wit_5_4_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Ha_sub: Znth (i - i) (sublist i (Zlength l_a) l_a) 0 = Znth i l_a 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  rewrite Ha_sub in *.
  set (out := unsigned_last_nbits
    (unsigned_last_nbits (Znth i l_a 0 + cy) 32 + Znth i l_b 0) 32).
  Exists (l_r ++ out :: nil) (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i) (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i) (val_r + out * 4294967296 ^ Zlength l_r).
  assert (Ha_bound: 0 <= Znth i l_a 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
    unfold UINT_MOD in *; lia.
  }
  assert (Hb_bound: 0 <= Znth i l_b 0 < UINT_MOD).
  {
    apply list_within_bound_Znth; try lia; try tauto.
  }
  assert (Hcy_bound: 0 <= cy < UINT_MOD) by (unfold UINT_MOD; lia).
  assert (Hout_bound: 0 <= out < UINT_MOD).
  {
    subst out.
    change UINT_MOD with (2 ^ 32).
    apply unsigned_Lastnbits_range; lia.
  }
  assert (list_within_bound UINT_MOD (out :: nil)).
  { simpl; tauto. }
  assert (Hsum:
    Znth i l_a 0 + Znth i l_b 0 + cy = out + UINT_MOD * 2).
  {
    change ((Znth i l_a 0 + cy) mod UINT_MOD < cy) in PreH2.
    change
      (((Znth i l_a 0 + cy) mod UINT_MOD + Znth i l_b 0) mod UINT_MOD
        < Znth i l_b 0) in PreH1.
    pose proof (Z_mod_3add_carry11
      (Znth i l_a 0) (Znth i l_b 0) cy UINT_MOD
      ltac:(unfold UINT_MOD; lia)
      Ha_bound Hb_bound Hcy_bound PreH2 PreH1) as Hcarry.
    subst out.
    exact Hcarry.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) out (sublist i (Zlength l_a) l_a) =
    out :: sublist (i + 1) (Zlength l_a) l_a).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  rewrite Hreplace_tail.
  split_pure_spatial.
  - unfold UINT_MOD in *.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l_a)
      (out :: sublist (i + 1) (Zlength l_a) l_a)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l_a - i = Zlength (out :: sublist (i + 1) (Zlength l_a) l_a)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l_r (out :: nil)).
    * dump_pre_spatial; lia.
    * match goal with H : _ = _ |- _ => rewrite H end.
      cancel.
  - unfold UINT_MOD in *.
    repeat split_pures.
    all: try (dump_pre_spatial; try assumption; try lia).
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_a) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH10.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite (sublist_split 0 (i + 1) i) ; try lia.
      rewrite (sublist_single 0 i l_b) ; try lia.
      rewrite list_to_Z_concat ; try lia ; try tauto.
      all: try (apply list_within_bound_sublist ; try lia ; try tauto).
      all: try (simpl ; split ; try tauto).
      rewrite PreH11.
      rewrite list_to_Z_cons, list_to_Z_nil.
      rewrite Zlength_sublist ; try lia.
      replace (i - 0) with i by lia. ring.
    + rewrite list_to_Z_concat ; try lia ; try tauto.
      rewrite PreH12.
      rewrite list_to_Z_cons, list_to_Z_nil.
      ring.
    + apply list_within_bound_concat ; try tauto.
    + rewrite Zlength_app ; rewrite Zlength_cons ; rewrite Zlength_nil ; lia.
    + rewrite PreH16.
      replace (val_a_prefix + Znth i l_a 0 * 4294967296 ^ i +
        (val_b_prefix + Znth i l_b 0 * 4294967296 ^ i))
        with ((val_a_prefix + val_b_prefix) +
          (Znth i l_a 0 + Znth i l_b 0) * 4294967296 ^ i) by ring.
      rewrite <- PreH19.
      rewrite Z.pow_add_r ; try lia.
Qed.
