From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_1_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_add_1_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_add_1_entail_wit_3_1_rp_eq_ap : mpn_add_1_entail_wit_3_1_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  rename PreH11 into Hlen_l'.
  rename PreH12 into Hval_sub.
  rename PreH13 into Hval_l'.
  rename PreH14 into Hbound_l'.
  rename PreH15 into Hbound_l.
  rename PreH18 into Hrec.
  set (new := unsigned_last_nbits (Znth (i - i) (sublist i (Zlength l) l) 0 + b) 32).
  Exists (l' ++ new :: nil) (list_to_Z UINT_MOD (sublist 0 (i + 1) l)) (list_to_Z UINT_MOD (l' ++ new :: nil)).
  Intros.
  assert (Hsub_i: Znth (i - i) (sublist i (Zlength l) l) 0 = Znth i l 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  assert (Hz_bound: 0 <= Znth i l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l i); try exact Hbound_l; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Happend_bound: list_within_bound UINT_MOD (l' ++ new :: nil)).
  { apply list_within_bound_concat; try exact Hbound_l'. exact Hsingle_bound. }
  assert (Hlen_app: Zlength (l' ++ new :: nil) = i + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hval_app:
    list_to_Z UINT_MOD (l' ++ new :: nil) = val2 + new * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat UINT_MOD ltac:(unfold UINT_MOD; lia));
      try exact Hbound_l'; try exact Hsingle_bound.
    rewrite Hlen_l'. rewrite list_to_Z_cons, list_to_Z_nil. rewrite Hval_l'. ring.
  }
  assert (Hsub_val:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) = val1 + Znth i l 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD ltac:(unfold UINT_MOD; lia) l i).
    - rewrite Hval_sub. nia.
    - lia.
    - exact Hbound_l.
  }
  assert (Huncarry: Znth i l 0 + b = new).
  {
    subst new.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    rewrite <- Hsub_i.
    apply Z_mod_add_uncarry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (l' ++ new :: nil) + 0 * UINT_MOD ^ (i + 1) =
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) + b0).
  {
    rewrite Hval_app, Hsub_val.
    replace (val1 + Znth i l 0 * UINT_MOD ^ i + b0)
      with ((val1 + b0) + Znth i l 0 * UINT_MOD ^ i) by ring.
    rewrite <- Hrec.
    replace (new * UINT_MOD ^ i)
      with ((Znth i l 0 + b) * UINT_MOD ^ i) by (rewrite Huncarry; ring).
    nia.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) new (sublist i (Zlength l) l) =
    new :: sublist (i + 1) (Zlength l) l).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  change (replace_Znth (i - i)
            (unsigned_last_nbits (Znth (i - i) (sublist i (Zlength l) l) 0 + b) 32)
            (sublist i (Zlength l) l))
    with (replace_Znth (i - i) new (sublist i (Zlength l) l)).
  rewrite Hreplace_tail.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l)
      (new :: sublist (i + 1) (Zlength l) l)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l - i = Zlength (new :: sublist (i + 1) (Zlength l) l)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l' (new :: nil)).
    * dump_pre_spatial; lia.
    * cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (replace (0 + 1) with 1 by lia; reflexivity);
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_entail_wit_3_2_rp_eq_ap : mpn_add_1_entail_wit_3_2_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  rename PreH11 into Hlen_l'.
  rename PreH12 into Hval_sub.
  rename PreH13 into Hval_l'.
  rename PreH14 into Hbound_l'.
  rename PreH15 into Hbound_l.
  rename PreH18 into Hrec.
  set (new := unsigned_last_nbits (Znth (i - i) (sublist i (Zlength l) l) 0 + b) 32).
  Exists (l' ++ new :: nil) (list_to_Z UINT_MOD (sublist 0 (i + 1) l)) (list_to_Z UINT_MOD (l' ++ new :: nil)).
  Intros.
  assert (Hsub_i: Znth (i - i) (sublist i (Zlength l) l) 0 = Znth i l 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  assert (Hz_bound: 0 <= Znth i l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l i); try exact Hbound_l; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Happend_bound: list_within_bound UINT_MOD (l' ++ new :: nil)).
  { apply list_within_bound_concat; try exact Hbound_l'. exact Hsingle_bound. }
  assert (Hlen_app: Zlength (l' ++ new :: nil) = i + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hval_app:
    list_to_Z UINT_MOD (l' ++ new :: nil) = val2 + new * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat UINT_MOD ltac:(unfold UINT_MOD; lia));
      try exact Hbound_l'; try exact Hsingle_bound.
    rewrite Hlen_l'. rewrite list_to_Z_cons, list_to_Z_nil. rewrite Hval_l'. ring.
  }
  assert (Hsub_val:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) = val1 + Znth i l 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD ltac:(unfold UINT_MOD; lia) l i).
    - rewrite Hval_sub. nia.
    - lia.
    - exact Hbound_l.
  }
  assert (Hcarry: Znth i l 0 + b = new + UINT_MOD).
  {
    subst new.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    rewrite <- Hsub_i.
    apply Z_mod_add_carry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (l' ++ new :: nil) + 1 * UINT_MOD ^ (i + 1) =
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) + b0).
  {
    rewrite Hval_app, Hsub_val.
    replace (UINT_MOD ^ (i + 1)) with (UINT_MOD * UINT_MOD ^ i).
    2:{ rewrite Z.pow_add_r; unfold UINT_MOD; try lia; ring. }
    replace (val1 + Znth i l 0 * UINT_MOD ^ i + b0)
      with ((val1 + b0) + Znth i l 0 * UINT_MOD ^ i) by ring.
    rewrite <- Hrec.
    replace (new * UINT_MOD ^ i + 1 * (UINT_MOD * UINT_MOD ^ i))
      with ((Znth i l 0 + b) * UINT_MOD ^ i) by (rewrite Hcarry; ring).
    nia.
  }
  assert (Hreplace_tail:
    replace_Znth (i - i) new (sublist i (Zlength l) l) =
    new :: sublist (i + 1) (Zlength l) l).
  {
    replace (i - i) with 0 by lia.
    apply replace_Znth_sublist_head.
    split; [lia | split; [lia | lia]].
  }
  change (replace_Znth (i - i)
            (unsigned_last_nbits (Znth (i - i) (sublist i (Zlength l) l) 0 + b) 32)
            (sublist i (Zlength l) l))
    with (replace_Znth (i - i) new (sublist i (Zlength l) l)).
  rewrite Hreplace_tail.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp i (i + 1) (Zlength l)
      (new :: sublist (i + 1) (Zlength l) l)).
    + dump_pre_spatial; lia.
    + replace (i + 1 - i) with 1 by lia.
    assert (Hlen_cons:
      Zlength l - i = Zlength (new :: sublist (i + 1) (Zlength l) l)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite Hlen_cons.
    rewrite sublist_cons_head.
    rewrite sublist_cons_tail_all.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp 0 i (i + 1) l' (new :: nil)).
    * dump_pre_spatial; lia.
    * cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (replace (0 + 1) with 1 by lia; reflexivity);
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_1 : mpn_add_1_entail_wit_4_1_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rename PreH9 into Hlen_l'.
  rename PreH10 into Hval_sub.
  rename PreH11 into Hval_l'.
  rename PreH12 into Hbound_l'.
  rename PreH13 into Hbound_l.
  rename PreH16 into Hrec.
  set (new := unsigned_last_nbits (Znth i l 0 + b) 32).
  assert (Hz_bound: 0 <= Znth i l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l i); try exact Hbound_l; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Happend_bound: list_within_bound UINT_MOD (l' ++ new :: nil)).
  { apply list_within_bound_concat; try exact Hbound_l'. exact Hsingle_bound. }
  assert (Hlen_app: Zlength (l' ++ new :: nil) = i + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hval_app:
    list_to_Z UINT_MOD (l' ++ new :: nil) = val2 + new * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat UINT_MOD ltac:(unfold UINT_MOD; lia));
      try exact Hbound_l'; try exact Hsingle_bound.
    rewrite Hlen_l'. rewrite list_to_Z_cons, list_to_Z_nil. rewrite Hval_l'. ring.
  }
  assert (Hsub_val:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) = val1 + Znth i l 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD ltac:(unfold UINT_MOD; lia) l i).
    - rewrite Hval_sub. nia.
    - lia.
    - exact Hbound_l.
  }
  assert (Huncarry: Znth i l 0 + b = new).
  {
    subst new.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    apply Z_mod_add_uncarry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (l' ++ new :: nil) + 0 * UINT_MOD ^ (i + 1) =
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) + b0).
  {
    rewrite Hval_app, Hsub_val.
    replace (val1 + Znth i l 0 * UINT_MOD ^ i + b0)
      with ((val1 + b0) + Znth i l 0 * UINT_MOD ^ i) by ring.
    rewrite <- Hrec.
    replace (new * UINT_MOD ^ i)
      with ((Znth i l 0 + b) * UINT_MOD ^ i) by (rewrite Huncarry; ring).
    nia.
  }
  exact Hmain.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_2 : mpn_add_1_entail_wit_4_1_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (new := unsigned_last_nbits (Znth i l 0 + b) 32).
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  apply list_within_bound_concat; try exact PreH12.
  exact Hsingle_bound.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_3 : mpn_add_1_entail_wit_4_1_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH9.
  lia.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_1_non_alias : mpn_add_1_entail_wit_4_1_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_1_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_1 : mpn_add_1_entail_wit_4_2_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rename PreH9 into Hlen_l'.
  rename PreH10 into Hval_sub.
  rename PreH11 into Hval_l'.
  rename PreH12 into Hbound_l'.
  rename PreH13 into Hbound_l.
  rename PreH16 into Hrec.
  set (new := unsigned_last_nbits (Znth i l 0 + b) 32).
  assert (Hz_bound: 0 <= Znth i l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l i); try exact Hbound_l; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Happend_bound: list_within_bound UINT_MOD (l' ++ new :: nil)).
  { apply list_within_bound_concat; try exact Hbound_l'. exact Hsingle_bound. }
  assert (Hlen_app: Zlength (l' ++ new :: nil) = i + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hval_app:
    list_to_Z UINT_MOD (l' ++ new :: nil) = val2 + new * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_concat UINT_MOD ltac:(unfold UINT_MOD; lia));
      try exact Hbound_l'; try exact Hsingle_bound.
    rewrite Hlen_l'. rewrite list_to_Z_cons, list_to_Z_nil. rewrite Hval_l'. ring.
  }
  assert (Hsub_val:
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) = val1 + Znth i l 0 * UINT_MOD ^ i).
  {
    rewrite (list_to_Z_list_append UINT_MOD ltac:(unfold UINT_MOD; lia) l i).
    - rewrite Hval_sub. nia.
    - lia.
    - exact Hbound_l.
  }
  assert (Hcarry: Znth i l 0 + b = new + UINT_MOD).
  {
    subst new.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    apply Z_mod_add_carry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (l' ++ new :: nil) + 1 * UINT_MOD ^ (i + 1) =
    list_to_Z UINT_MOD (sublist 0 (i + 1) l) + b0).
  {
    rewrite Hval_app, Hsub_val.
    replace (UINT_MOD ^ (i + 1)) with (UINT_MOD * UINT_MOD ^ i).
    2:{ rewrite Z.pow_add_r; unfold UINT_MOD; try lia; ring. }
    replace (val1 + Znth i l 0 * UINT_MOD ^ i + b0)
      with ((val1 + b0) + Znth i l 0 * UINT_MOD ^ i) by ring.
    rewrite <- Hrec.
    replace (new * UINT_MOD ^ i + UINT_MOD * UINT_MOD ^ i)
      with ((Znth i l 0 + b) * UINT_MOD ^ i) by (rewrite Hcarry; ring).
    nia.
  }
  exact Hmain.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_2 : mpn_add_1_entail_wit_4_2_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  set (new := unsigned_last_nbits (Znth i l 0 + b) 32).
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  apply list_within_bound_concat; try exact PreH12.
  exact Hsingle_bound.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_3 : mpn_add_1_entail_wit_4_2_non_alias_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH9.
  lia.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_4_2_non_alias : mpn_add_1_entail_wit_4_2_non_alias.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_1.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_2.
  + Goal_apply proof_of_mpn_add_1_entail_wit_4_2_non_alias_split_goal_3.
Qed.

Lemma proof_of_mpn_add_1_entail_wit_5_1_rp_eq_ap : mpn_add_1_entail_wit_5_1_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst i.
  set (new := unsigned_last_nbits (Znth 0 l 0 + b0) 32).
  Exists (new :: nil) (list_to_Z UINT_MOD (sublist 0 1 l)) (list_to_Z UINT_MOD (new :: nil)).
  assert (Hsub_0: Znth (0 - 0) (sublist 0 (Zlength l) l) 0 = Znth 0 l 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  assert (Hz_bound: 0 <= Znth 0 l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l 0); try exact PreH11; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Hval_single: list_to_Z UINT_MOD (new :: nil) = new).
  { rewrite list_to_Z_cons, list_to_Z_nil. ring. }
  assert (Hsub_val: list_to_Z UINT_MOD (sublist 0 1 l) = Znth 0 l 0).
  { rewrite (sublist_single 0); try lia. rewrite list_to_Z_cons, list_to_Z_nil. ring. }
  assert (Huncarry: Znth 0 l 0 + b0 = new).
  {
    subst new.
    rewrite Hsub_0 in PreH1.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    apply Z_mod_add_uncarry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (new :: nil) + 0 * UINT_MOD ^ (0 + 1) =
    list_to_Z UINT_MOD (sublist 0 1 l) + b0).
  { rewrite Hval_single, Hsub_val. rewrite <- Huncarry. ring. }
  assert (Hreplace_tail:
    replace_Znth 0 new (sublist 0 (Zlength l) l) =
    new :: sublist 1 (Zlength l) l).
  { apply replace_Znth_sublist_head. split; [lia | split; [lia | lia]]. }
  rewrite Hsub_0.
  change (replace_Znth (0 - 0)
            (unsigned_last_nbits (Znth 0 l 0 + b0) 32)
            (sublist 0 (Zlength l) l))
    with (replace_Znth 0 new (sublist 0 (Zlength l) l)).
  rewrite Hreplace_tail.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp 0 1 (Zlength l)
      (new :: sublist 1 (Zlength l) l)).
    + dump_pre_spatial; lia.
    + replace (1 - 0) with 1 by lia.
    assert (Hlen_cons:
      Zlength l = Zlength (new :: sublist 1 (Zlength l) l)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite sublist_cons_head.
    replace (sublist 1 (Zlength l) (new :: sublist 1 (Zlength l) l))
      with (sublist 1 (Zlength (new :: sublist 1 (Zlength l) l))
        (new :: sublist 1 (Zlength l) l))
      by (rewrite <- Hlen_cons; reflexivity).
    replace (Zlength l - 0) with (Zlength (new :: sublist 1 (Zlength l) l))
      by (rewrite <- Hlen_cons; lia).
    rewrite sublist_cons_tail_all.
    replace (0 + 1) with 1 by lia.
    rewrite UIntArray.seg_empty.
    Intros.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (replace (0 + 1) with 1 by lia; reflexivity);
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_entail_wit_5_2_rp_eq_ap : mpn_add_1_entail_wit_5_2_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst i.
  set (new := unsigned_last_nbits (Znth 0 l 0 + b0) 32).
  Exists (new :: nil) (list_to_Z UINT_MOD (sublist 0 1 l)) (list_to_Z UINT_MOD (new :: nil)).
  assert (Hsub_0: Znth (0 - 0) (sublist 0 (Zlength l) l) 0 = Znth 0 l 0).
  { rewrite Znth_sublist by lia. f_equal; lia. }
  assert (Hz_bound: 0 <= Znth 0 l 0 < UINT_MOD).
  { apply (list_within_bound_Znth_bound UINT_MOD l 0); try exact PreH11; lia. }
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Hval_single: list_to_Z UINT_MOD (new :: nil) = new).
  { rewrite list_to_Z_cons, list_to_Z_nil. ring. }
  assert (Hsub_val: list_to_Z UINT_MOD (sublist 0 1 l) = Znth 0 l 0).
  { rewrite (sublist_single 0); try lia. rewrite list_to_Z_cons, list_to_Z_nil. ring. }
  assert (Hcarry: Znth 0 l 0 + b0 = new + UINT_MOD).
  {
    subst new.
    rewrite Hsub_0 in PreH1.
    unfold unsigned_last_nbits in *.
    change (2 ^ 32) with UINT_MOD in *.
    apply Z_mod_add_carry; unfold UINT_MOD in *; try lia.
  }
  assert (Hmain:
    list_to_Z UINT_MOD (new :: nil) + 1 * UINT_MOD ^ (0 + 1) =
    list_to_Z UINT_MOD (sublist 0 1 l) + b0).
  {
    rewrite Hval_single, Hsub_val.
    replace (UINT_MOD ^ (0 + 1)) with UINT_MOD by (unfold UINT_MOD; reflexivity).
    lia.
  }
  assert (Hreplace_tail:
    replace_Znth 0 new (sublist 0 (Zlength l) l) =
    new :: sublist 1 (Zlength l) l).
  { apply replace_Znth_sublist_head. split; [lia | split; [lia | lia]]. }
  rewrite Hsub_0.
  change (replace_Znth (0 - 0)
            (unsigned_last_nbits (Znth 0 l 0 + b0) 32)
            (sublist 0 (Zlength l) l))
    with (replace_Znth 0 new (sublist 0 (Zlength l) l)).
  rewrite Hreplace_tail.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_split_to_seg rp 0 1 (Zlength l)
      (new :: sublist 1 (Zlength l) l)).
    + dump_pre_spatial; lia.
    + replace (1 - 0) with 1 by lia.
    assert (Hlen_cons:
      Zlength l = Zlength (new :: sublist 1 (Zlength l) l)).
    { rewrite Zlength_cons, Zlength_sublist; lia. }
    rewrite sublist_cons_head.
    replace (sublist 1 (Zlength l) (new :: sublist 1 (Zlength l) l))
      with (sublist 1 (Zlength (new :: sublist 1 (Zlength l) l))
        (new :: sublist 1 (Zlength l) l))
      by (rewrite <- Hlen_cons; reflexivity).
    replace (Zlength l - 0) with (Zlength (new :: sublist 1 (Zlength l) l))
      by (rewrite <- Hlen_cons; lia).
    rewrite sublist_cons_tail_all.
    replace (0 + 1) with 1 by lia.
    rewrite UIntArray.seg_empty.
    Intros.
    repeat cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (replace (0 + 1) with 1 by lia; reflexivity);
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_entail_wit_6_1_non_alias : mpn_add_1_entail_wit_6_1_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst i.
  set (new := unsigned_last_nbits (Znth 0 l 0 + b0) 32).
  rewrite UIntArray.seg_single.
  rewrite UIntArray.seg_to_full.
  replace (rp + 0 * sizeof ( UINT )) with rp by lia.
  replace (0 + 1 - 0) with 1 by lia.
  replace (0 + 1) with 1 by lia.
  Exists (new :: nil) (list_to_Z UINT_MOD (sublist 0 1 l)) (list_to_Z UINT_MOD (new :: nil)).
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Hmain:
    list_to_Z UINT_MOD (new :: nil) + 0 * UINT_MOD ^ 1 =
    list_to_Z UINT_MOD (sublist 0 1 l) + b0).
  {
    subst new.
    rewrite (sublist_single 0); try lia.
    rewrite !list_to_Z_cons, !list_to_Z_nil.
    unfold unsigned_last_nbits in *.
    replace (2 ^ 32) with 4294967296 in * by reflexivity.
    pose proof (Z_mod_add_uncarry (Znth 0 l 0) b0 4294967296
      ltac:(lia) ltac:(apply list_within_bound_Znth; try lia; auto)
      ltac:(lia) PreH1) as Hsum.
    rewrite <- Hsum.
    lia.
  }
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.full_to_seg rp 1 (new :: nil)).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_entail_wit_6_2_non_alias : mpn_add_1_entail_wit_6_2_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst i.
  set (new := unsigned_last_nbits (Znth 0 l 0 + b0) 32).
  rewrite UIntArray.seg_single.
  rewrite UIntArray.seg_to_full.
  replace (rp + 0 * sizeof ( UINT )) with rp by lia.
  replace (0 + 1 - 0) with 1 by lia.
  replace (0 + 1) with 1 by lia.
  Exists (new :: nil) (list_to_Z UINT_MOD (sublist 0 1 l)) (list_to_Z UINT_MOD (new :: nil)).
  assert (Hnew_range: 0 <= new < UINT_MOD).
  { subst new. change UINT_MOD with (2 ^ 32). apply unsigned_Lastnbits_range. lia. }
  assert (Hsingle_bound: list_within_bound UINT_MOD (new :: nil)).
  { simpl. split; [exact Hnew_range | tauto]. }
  assert (Hmain:
    list_to_Z UINT_MOD (new :: nil) + 1 * UINT_MOD ^ 1 =
    list_to_Z UINT_MOD (sublist 0 1 l) + b0).
  {
    subst new.
    rewrite (sublist_single 0); try lia.
    rewrite !list_to_Z_cons, !list_to_Z_nil.
    unfold unsigned_last_nbits in *.
    replace (2 ^ 32) with 4294967296 in * by reflexivity.
    pose proof (Z_mod_add_carry (Znth 0 l 0) b0 4294967296
      ltac:(lia) ltac:(apply list_within_bound_Znth; try lia; auto)
      ltac:(lia) PreH1) as Hsum.
    unfold UINT_MOD in *.
    lia.
  }
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.full_to_seg rp 1 (new :: nil)).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons, Zlength_nil; lia).
Qed.

Lemma proof_of_mpn_add_1_return_wit_1_rp_eq_ap : mpn_add_1_return_wit_1_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  Exists val2.
  split_pure_spatial.
  - rewrite Zsublist_nil by lia.
    replace (Zlength l') with n by lia.
    replace (Zlength l) with n by lia.
    sep_apply_l_atomic
      (UIntArray.seg_merge_to_seg rp 0 n n l' (@nil Z)).
    + dump_pre_spatial; lia.
    + rewrite app_nil_r.
      sep_apply_l_atomic (UIntArray.seg_to_full rp 0 n l').
      replace (rp + 0 * sizeof(UINT)) with rp by lia.
      replace (n - 0) with n by lia.
      unfold mpd_store_Z, mpd_store_list.
      Exists l'.
      split_pure_spatial.
      * rewrite Hi.
        cancel.
      * repeat split_pures; dump_pre_spatial; try assumption; try lia;
          try (split; assumption).
  - Intros.
    rewrite Hi in PreH9, PreH15.
    rewrite (sublist_self l n) in PreH9 by lia.
    rewrite PreH14 in PreH9.
    repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (split; assumption).
Qed.

Lemma proof_of_mpn_add_1_return_wit_2_non_alias : mpn_add_1_return_wit_2_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  Exists val2.
  rewrite Hi.
  rewrite UIntArray.undef_seg_empty.
  unfold mpd_store_Z, mpd_store_list.
  Exists l.
  Exists l'.
  split_pure_spatial.
  - sep_apply (UIntArray.seg_to_full rp 0 n l').
    replace (rp + 0 * sizeof(UINT)) with rp by lia.
    replace (n - 0) with n by lia.
    rewrite Hi.
    rewrite PreH13.
    cancel.
  - rewrite Hi in PreH9, PreH15.
    rewrite (sublist_self l n) in PreH9 by lia.
    rewrite PreH14 in PreH9.
    repeat split_pures; dump_pre_spatial; try assumption; try lia;
      try (split; assumption).
Qed.

Lemma proof_of_mpn_add_1_which_implies_wit_1 : mpn_add_1_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l1.
  Exists l1.
  rewrite <- H0.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_add_1_which_implies_wit_2 : mpn_add_1_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l1.
  Exists l1.
  rewrite <- H0.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_mpn_add_1_which_implies_wit_3_split_goal_spatial : mpn_add_1_which_implies_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros.
  prop_apply (UIntArray.full_Zlength ap n l).
  Intros.
  sep_apply_l_atomic (UIntArray.full_split_to_seg ap 0 n l).
  - dump_pre_spatial; lia.
  - rewrite Zsublist_nil by lia.
    replace n with (Zlength l) by lia.
    rewrite (sublist_self l (Zlength l)) by lia.
    rewrite UIntArray.seg_empty.
    Intros.
    cancel.
Qed.

Lemma proof_of_mpn_add_1_which_implies_wit_3 : mpn_add_1_which_implies_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_add_1_which_implies_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_mpn_add_1_non_alias_entail_basic : mpn_add_1_non_alias_entail_basic.
Proof.
  LLM_pre_process ltac:(int_auto).
  Intros.
  unfold mpd_store_Z at 1.
  Intros l.
  unfold mpd_store_list.
  assert (Hlen : Zlength l = n) by lia.
  rewrite Hlen.
  prop_apply (UIntArray_undef_full_full_base_neq rp ap n l ltac:(lia) Hlen).
  Intros.
  sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_exact ap n l val Hlen ltac:(tauto) ltac:(tauto)).
  Exists val b.
  split_pure_spatial.
  - sepcon_right_assoc.
    cancel.
    Intros_r retval.
    apply_sepcon_adjoint.
    Intros val'.
    Exists val'.
    split_pure_spatial; [cancel | dump_pre_spatial; assumption].
  - repeat split_pures; dump_pre_spatial; auto; lia.
Qed.
