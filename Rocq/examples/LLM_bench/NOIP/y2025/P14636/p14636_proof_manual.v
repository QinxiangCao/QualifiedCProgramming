From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_goal.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_counting p14636_pair_count.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14636.p14636_lib.
Local Open Scope sac.

Lemma proof_of_sale_power_entail_wit_1 : sale_power_entail_wit_1.
Proof.
  unfold sale_power_entail_wit_1. left.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto | apply sale_modpow_init; lia]).
  subst base. subst exponent.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first [assumption | reflexivity | lia | apply sale_modpow_init; assumption].
Qed.

Lemma proof_of_sale_power_entail_wit_2_1 : sale_power_entail_wit_2_1.
Proof.
  unfold sale_power_entail_wit_2_1. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  all: split_pures.
  all: try cancel.
  all: dump_pre_spatial.
  all: first
    [ apply sale_modpow_step_odd; assumption
    | apply sale_quot_two_le_upper; lia
    | apply Z.quot_pos; lia
    | (rewrite sale_cast_mul_mod by assumption; apply sale_rem_bound; lia)
    | apply sale_modpow_bound; assumption ].
Qed.

Lemma proof_of_sale_power_entail_wit_2_2 : sale_power_entail_wit_2_2.
Proof.
  unfold sale_power_entail_wit_2_2. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  all: split_pures.
  all: try cancel.
  all: dump_pre_spatial.
  all: first
    [ apply sale_modpow_step_even; assumption
    | apply sale_quot_two_le_upper; lia
    | apply Z.quot_pos; lia
    | (rewrite sale_cast_mul_mod by assumption; apply sale_rem_bound; lia)
    | apply sale_modpow_bound; assumption ].
Qed.

Lemma proof_of_sale_power_return_wit_1 : sale_power_return_wit_1.
Proof.
  unfold sale_power_return_wit_1. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  all: split_pures.
  all: try cancel.
  all: dump_pre_spatial.
  all: exact (sale_modpow_return b e result exponent base PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_sale_count_safety_wit_16 : sale_count_safety_wit_16.
Proof.
  unfold sale_count_safety_wit_16. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (t - 1) fs 0 < 998244353) by (apply PreH10; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_21 : sale_count_safety_wit_21.
Proof.
  unfold sale_count_safety_wit_21. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hpow : 0 <= Znth (t - 1) ps 0 < 998244353) by (apply PreH11; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_33 : sale_count_safety_wit_33.
Proof.
  unfold sale_count_safety_wit_33. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hinv : 0 <= Znth u gs 0 < 998244353) by (apply PreH12; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_45 : sale_count_safety_wit_45.
Proof.
  unfold sale_count_safety_wit_45. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hval : 1 <= Znth j values 0 <= 1000000000) by (apply PreH19; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_49 : sale_count_safety_wit_49.
Proof.
  unfold sale_count_safety_wit_49. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hval_b : 1 <= Znth (boundary - 1) values 0 <= 1000000000) by (apply PreH18; lia).
  all: assert (Hval_j : 1 <= Znth j values 0 <= 1000000000) by (apply PreH18; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_59 : sale_count_safety_wit_59.
Proof.
  unfold sale_count_safety_wit_59. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH20; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH21; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_64 : sale_count_safety_wit_64.
Proof.
  unfold sale_count_safety_wit_64. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH22; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_69 : sale_count_safety_wit_69.
Proof.
  unfold sale_count_safety_wit_69. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH20; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_75 : sale_count_safety_wit_75.
Proof.
  unfold sale_count_safety_wit_75. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_81 : sale_count_safety_wit_81.
Proof.
  unfold sale_count_safety_wit_81. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH20; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hpow_s : 0 <= Znth (n - boundary) ps 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_choose : 0 <= Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353) (y := Znth ((j - 1) - r) gs 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_85 : sale_count_safety_wit_85.
Proof.
  unfold sale_count_safety_wit_85. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hpow_s : 0 <= Znth (n - boundary) ps 0 < 998244353) by (apply PreH23; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_choose : 0 <= Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353) (y := Znth ((j - 1) - r) gs 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_89 : sale_count_safety_wit_89.
Proof.
  unfold sale_count_safety_wit_89. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH20; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hpow_s : 0 <= Znth (n - boundary) ps 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_choose : 0 <= Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_term : 0 <= Z.rem (Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 * Znth (n - boundary) ps 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353) (y := Znth ((j - 1) - r) gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353) (y := Znth (n - boundary) ps 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_92 : sale_count_safety_wit_92.
Proof.
  unfold sale_count_safety_wit_92. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hfac : 0 <= Znth (j - 1) fs 0 < 998244353) by (apply PreH21; lia).
  all: assert (Hinv_r : 0 <= Znth r gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hinv_s : 0 <= Znth ((j - 1) - r) gs 0 < 998244353) by (apply PreH22; lia).
  all: assert (Hpow_s : 0 <= Znth (n - boundary) ps 0 < 998244353) by (apply PreH23; lia).
  all: assert (Hmod_fac_r : 0 <= Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_choose : 0 <= Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: assert (Hmod_term : 0 <= Z.rem (Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353 * Znth (n - boundary) ps 0) 998244353 < 998244353) by (apply sale_rem_bound; nia).
  all: rewrite sale_cast_mul_mod with (x := Znth (j - 1) fs 0) (y := Znth r gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353) (y := Znth ((j - 1) - r) gs 0) by lia.
  all: rewrite sale_cast_mul_mod with (x := Z.rem (Z.rem (Znth (j - 1) fs 0 * Znth r gs 0) 998244353 * Znth ((j - 1) - r) gs 0) 998244353) (y := Znth (n - boundary) ps 0) by lia.
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_111 : sale_count_safety_wit_111.
Proof.
  unfold sale_count_safety_wit_111. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hpow : 0 <= Znth n ps 0 < 998244353) by (apply PreH14; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_safety_wit_112 : sale_count_safety_wit_112.
Proof.
  unfold sale_count_safety_wit_112. left.
  pre_process_default.
  split_pures; dump_pre_spatial.
  all: assert (Hpow : 0 <= Znth n ps 0 < 998244353) by (apply PreH14; lia).
  all: nia.
Qed.

Lemma proof_of_sale_count_entail_wit_1 : sale_count_entail_wit_1.
Proof.
  unfold sale_count_entail_wit_1. left.
  pre_process_default.
  Exists original oldfac oldinv oldpower.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    assumption.
    assumption.
    assumption.
    assumption.
    lia.
    lia.
    reflexivity.
    exact PreH1.
    intro x_0; intro y_0; intro Hxy_0; lia.
Qed.

Lemma proof_of_sale_count_entail_wit_2 : sale_count_entail_wit_2.
Proof.
  unfold sale_count_entail_wit_2. left.
  pre_process_default.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: try first [assumption | reflexivity | lia | nia | int_auto].
    destruct (Z.eq_dec x s) as [Hxs|Hxs]; [subst; lia | lia].
Qed.

Lemma proof_of_sale_count_entail_wit_4 : sale_count_entail_wit_4.
Proof.
  unfold sale_count_entail_wit_4. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n
    (replace_Znth pick (Znth s values 0) (replace_Znth s (Znth pick values 0) values))). Intros.
  pose proof (sale_Zlength_replace_Znth values s (Znth pick values 0)) as HlenS.
  pose proof (sale_Zlength_replace_Znth (replace_Znth s (Znth pick values 0) values) pick
    (Znth s values 0)) as HlenP.
  assert (HLen : Zlength values = n) by lia.
  assert (Hpick : pick < n) by lia.
  pose proof (sale_swap_progress_preserves values n s pick q HLen
    PreH6 PreH7 PreH10 Hpick PreH8 PreH9 PreH1
    PreH13 PreH14 PreH15 PreH16) as Hpres.
  cbv zeta in Hpres.
  Exists (replace_Znth pick (Znth s values 0) (replace_Znth s (Znth pick values 0) values)) fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first
      [ exact PreH2
      | exact PreH3
      | exact PreH4
      | exact PreH5
      | lia
      | (eapply Permutation_trans; [exact PreH12|]; apply Permutation_sym; apply sale_perm_swap_Z; lia)
      | exact (proj1 Hpres)
      | exact (proj1 (proj2 Hpres))
      | exact (proj2 (proj2 Hpres)) ].
Qed.

Lemma proof_of_sale_count_entail_wit_5 : sale_count_entail_wit_5.
Proof.
  unfold sale_count_entail_wit_5. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength fac (n + 1) (replace_Znth 0 1 fs)). Intros.
  prop_apply (IntArray.full_Zlength power (n + 1) (replace_Znth 0 1 ps)). Intros.
  prop_apply (IntArray.full_Zlength invfac (n + 1) gs). Intros.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  pose proof (sale_Zlength_replace_Znth fs 0 1) as HfsLenOld.
  pose proof (sale_Zlength_replace_Znth ps 0 1) as HpsLenOld.
  assert (HfsLen : Zlength fs = n + 1) by lia.
  assert (HpsLen : Zlength ps = n + 1) by lia.
  assert (Hs : s = n) by lia.
  Exists values (replace_Znth 0 1 fs) gs (replace_Znth 0 1 ps).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    assumption.
    assumption.
    assumption.
    assumption.
    lia.
    lia.
    assumption.
    exact PreH9.
    + intro v_2; intro Hv_2.
      assert (Hv20 : v_2 = 0) by lia. subst v_2.
      rewrite sale_Znth_replace_same by lia.
      split; lia.
    + intro v_3; intro Hv_3.
      assert (Hv30 : v_3 = 0) by lia. subst v_3.
      rewrite sale_Znth_replace_same by lia.
      split; lia.
    + subst s.
      assert (Hsub : sublist 0 n values = values).
      { apply sublist_self; lia. }
      rewrite Hsub in PreH10. exact PreH10.
    + unfold sale_factorials. intros k Hk.
      assert (Hk0 : k = 0) by lia. subst k.
      rewrite sale_Znth_replace_same by lia.
      vm_compute; reflexivity.
    + unfold sale_powers. intros k Hk.
      assert (Hk0 : k = 0) by lia. subst k.
      rewrite sale_Znth_replace_same by lia.
      vm_compute; reflexivity.
Qed.

Lemma proof_of_sale_count_entail_wit_6 : sale_count_entail_wit_6.
Proof.
  unfold sale_count_entail_wit_6. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength fac (n + 1)
    (replace_Znth t (signed_last_nbits (((Znth (t-1) fs 0) * t) % 998244353) 32) fs)). Intros.
  prop_apply (IntArray.full_Zlength power (n + 1)
    (replace_Znth t (signed_last_nbits (((Znth (t-1) ps 0) * 2) % 998244353) 32) ps)). Intros.
  pose proof (sale_Zlength_replace_Znth fs t
    (signed_last_nbits (((Znth (t-1) fs 0) * t) % 998244353) 32)) as HfsLenOld.
  pose proof (sale_Zlength_replace_Znth ps t
    (signed_last_nbits (((Znth (t-1) ps 0) * 2) % 998244353) 32)) as HpsLenOld.
  assert (HfsLen : t < Zlength fs) by lia.
  assert (HpsLen : t < Zlength ps) by lia.
  Exists values (replace_Znth t (signed_last_nbits (((Znth (t-1) fs 0) * t) % 998244353) 32) fs) gs (replace_Znth t (signed_last_nbits (((Znth (t-1) ps 0) * 2) % 998244353) 32) ps).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    assumption.
    assumption.
    assumption.
    assumption.
    lia.
    lia.
    assumption.
    exact PreH9.
    + intro v_2; intro Hv_2.
      exact (sale_factorials_range_updated fs t v_2 ltac:(lia) HfsLen PreH13 Hv_2).
    + intro v_3; intro Hv_3.
      exact (sale_powers_range_updated ps t v_3 ltac:(lia) HpsLen PreH14 Hv_3).
    + assumption.
    + exact (sale_factorials_step fs t ltac:(lia) HfsLen PreH13).
    + exact (sale_powers_step ps t ltac:(lia) HpsLen PreH14).
Qed.

Lemma proof_of_sale_count_entail_wit_7 : sale_count_entail_wit_7.
Proof.
  unfold sale_count_entail_wit_7. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength invfac (n + 1) (replace_Znth n retval gs)). Intros.
  pose proof (sale_Zlength_replace_Znth gs n retval) as HgsLenOld.
  assert (HgsLen : Zlength gs = n + 1) by lia.
  assert (Ht : t = n + 1) by lia.
  subst t.
  Exists values fs (replace_Znth n retval gs) ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    assumption.
    assumption.
    assumption.
    assumption.
    lia.
    lia.
    assumption.
    exact PreH12.
    exact PreH13.
    exact PreH14.
    + intro v_4; intro Hv_4.
      assert (Hv4n : v_4 = n) by lia. subst v_4.
      rewrite sale_Znth_replace_same by lia.
      split; [exact PreH2 | exact PreH3].
    + assumption.
    + exact PreH16.
    + exact PreH17.
    + unfold sale_inverse_factorials. intros k Hk.
      assert (Hkn : k = n) by lia. subst k.
      rewrite sale_Znth_replace_same by lia.
      rewrite PreH1.
      unfold sale_modpow.
      assert (Hfsn : Znth n fs 0 = factorial n mod 998244353)
        by (apply PreH16; lia).
      rewrite Hfsn.
      reflexivity.
Qed.

Lemma proof_of_sale_count_entail_wit_8 : sale_count_entail_wit_8.
Proof.
  unfold sale_count_entail_wit_8. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength invfac (n + 1)
    (replace_Znth (u-1) (signed_last_nbits (((Znth u gs 0) * u) % 998244353) 32) gs)). Intros.
  pose proof (sale_Zlength_replace_Znth gs (u-1)
    (signed_last_nbits (((Znth u gs 0) * u) % 998244353) 32)) as HgsLenOld.
  assert (HgsLen : Zlength gs = n + 1) by lia.
  Exists values fs (replace_Znth (u-1) (signed_last_nbits (((Znth u gs 0) * u) % 998244353) 32) gs) ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    exact PreH2.
    exact PreH3.
    exact PreH4.
    exact PreH5.
    lia.
    lia.
    exact PreH8.
    exact PreH9.
    exact PreH10.
    exact PreH11.
    + intro v_4; intro Hv_4.
      destruct (Z.eq_dec v_4 (u-1)) as [HvEq | HvEq].
      * subst v_4.
        assert (Hgu : 0 <= Znth u gs 0 /\ Znth u gs 0 < 998244353)
          by (apply PreH12; lia).
        assert (Hcast : signed_last_nbits (Z.rem (Znth u gs 0 * u) 998244353) 32 =
            Z.rem (Znth u gs 0 * u) 998244353)
          by (apply sale_cast_mul_mod; [exact (proj1 Hgu) | lia]).
        rewrite sale_Znth_replace_same by lia.
        rewrite Hcast.
        apply sale_rem_bound.
        -- apply Z.mul_nonneg_nonneg; [exact (proj1 Hgu) | lia].
        -- lia.
      * rewrite sale_Znth_replace_diff by (try exact HvEq; lia).
        apply PreH12; lia.
    + exact PreH13.
    + exact PreH14.
    + exact PreH15.
    + exact (sale_inverse_factorials_descend gs u (n+1)
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH12 PreH16).
Qed.

Lemma proof_of_sale_count_entail_wit_9 : sale_count_entail_wit_9.
Proof.
  unfold sale_count_entail_wit_9. left.
  pre_process_default.
  assert (Hu : u = 0) by lia.
  subst u.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    exact PreH2.
    exact PreH3.
    exact PreH4.
    exact PreH5.
    lia.
    lia.
    lia.
    lia.
    exact PreH8.
    exact PreH9.
    exact PreH10.
    exact PreH12.
    exact PreH11.
    exact PreH13.
    exact PreH14.
    exact PreH15.
    exact PreH16.
    + unfold sale_bad_prefix.
      vm_compute; reflexivity.
Qed.

Lemma proof_of_sale_count_entail_wit_10 : sale_count_entail_wit_10.
Proof.
  unfold sale_count_entail_wit_10. left.
  pre_process_default.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    exact PreH3.
    exact PreH4.
    exact PreH5.
    exact PreH6.
    exact PreH7.
    exact PreH2.
    reflexivity.
    lia.
    lia.
    lia.
    lia.
    lia.
    lia.
    exact PreH9.
    exact PreH10.
    exact PreH11.
    exact PreH12.
    exact PreH13.
    exact PreH14.
    exact PreH15.
    exact PreH16.
    exact PreH17.
    exact PreH18.
    exact PreH19.
    exact PreH20.
    + intro x_0; intro Hx_0. lia.
Qed.

Lemma proof_of_sale_count_entail_wit_11 : sale_count_entail_wit_11.
Proof.
  unfold sale_count_entail_wit_11. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  assert (Hvlen : Zlength values = n) by assumption.
  assert (Hmono : Znth j values 0 <= Znth (j-1) values 0) by
    (exact (decreasing_Znth__count_semantics values (j-1) j PreH24
      ltac:(lia) ltac:(lia) ltac:(lia))).
  assert (HboundaryLower : j + 1 <= boundary).
  { destruct (Z_le_gt_dec boundary j) as [Hble | Hbgt].
    - exfalso.
      assert (Holdj : Znth j values 0 + Znth (j-1) values 0 < Znth i values 0)
        by (apply PreH29; lia).
      lia.
    - lia. }
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    exact PreH4.
    exact PreH5.
    exact PreH6.
    exact PreH7.
    exact PreH8.
    exact PreH9.
    exact PreH10.
    exact PreH11.
    exact PreH12.
    exact PreH13.
    exact PreH3.
    exact HboundaryLower.
    exact PreH16.
    exact PreH17.
    exact PreH18.
    exact PreH19.
    exact PreH20.
    exact PreH21.
    exact PreH22.
    exact PreH23.
    exact PreH24.
    exact PreH25.
    exact PreH26.
    exact PreH27.
    exact PreH28.
    exact PreH2.
    exact PreH1.
    + intro x_0; intro Hx_0.
      assert (Holdx : Znth x_0 values 0 + Znth (j-1) values 0 < Znth i values 0)
        by (apply PreH29; exact Hx_0).
      lia.
Qed.

Section SaleFirstBoundaryCase.
Local Open Scope Z_scope.

Lemma sale_count_below_boundary : forall (a : list Z) (n boundary cutoff : Z),
  Zlength a = n ->
  1 <= boundary <= n ->
  decreasing a ->
  cutoff <= Znth (boundary - 1) a 0 ->
  (forall x, boundary <= x < n -> Znth x a 0 < cutoff) ->
  Zlength (filter (fun x => x <? cutoff) a) = n - boundary.
Proof.
  intros a n boundary cutoff Hlength Hboundary Hsorted Hlast Hafter.
  subst n.
  apply sale_filter_count_cut; try lia; [|exact Hafter].
  intros x Hx.
  destruct (Z.eq_dec x (boundary - 1)) as [-> | Hne].
  - exact Hlast.
  - pose proof (sale_decreasing_indexed a Hsorted x (boundary - 1)
      ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma sale_accumulate_bad_term :
  forall (a f g p : list Z) (n m i j boundary r bad : Z),
  Zlength a = n ->
  sale_factorials f (n + 1) ->
  sale_inverse_factorials g 0 (n + 1) ->
  sale_powers p (n + 1) ->
  0 <= i -> i + 1 <= j -> j < n ->
  r = m - i - 2 -> 0 <= r -> r <= j - 1 ->
  0 <= boundary -> boundary <= n -> n <= 5000 ->
  Znth j a 0 < Znth i a 0 -> Znth i a 0 < 2 * Znth j a 0 ->
  Zlength (filter (fun x => x <? Znth i a 0 - Znth j a 0) a) = n - boundary ->
  0 <= bad ->
  bad = sale_bad_prefix a m i j ->
  let first := signed_last_nbits ((Znth (j - 1) f 0 * Znth r g 0) % 998244353) 32 in
  let ways := signed_last_nbits ((first * Znth (j - 1 - r) g 0) % 998244353) 32 in
  let term := signed_last_nbits ((ways * Znth (n - boundary) p 0) % 998244353) 32 in
  let next := (bad + term) % 998244353 in
  (0 <= next < 998244353) /\ next = sale_bad_prefix a m i (j + 1).
Proof.
  intros a f g p n m i j boundary r bad Hlen Hf Hg Hp Hi Hij Hjn Hr Hr0 Hrk
    Hb0 Hbn Hn Hadiff Hatwice Hcount Hbad0 Hbad.
  pose proof (sale_bad_term_program f g p a n m i j boundary r Hlen Hf Hg Hp
    Hi Hij Hjn Hr Hr0 Hrk Hb0 Hbn Hn Hadiff Hatwice Hcount) as Hterm.
  cbv zeta in Hterm |- *.
  rewrite Hterm.
  assert (Hmod : 0 < 998244353) by reflexivity.
  pose proof (sale_bad_term_nonneg a m i j) as Hpositive.
  assert (Hsum : 0 <= bad + sale_bad_term a m i j % 998244353).
  { pose proof (sale_rem_bound (sale_bad_term a m i j) 998244353 Hpositive Hmod).
    lia. }
  split.
  - exact (sale_rem_bound _ _ Hsum Hmod).
  - rewrite (sale_bad_prefix_succ a m i j Hij).
    rewrite <- Hbad.
    rewrite (Z.rem_mod_nonneg _ _ Hsum Hmod).
    rewrite (Z.rem_mod_nonneg _ _ Hpositive Hmod).
    apply Z.add_mod_idemp_r. lia.
Qed.

Lemma proof_of_sale_count_entail_wit_13_1 : sale_count_entail_wit_13_1.
Proof.
  unfold sale_count_entail_wit_13_1. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  assert (Hlen : Zlength values = n) by lia.
  assert (Hfrontier : Znth i values 0 - Znth j values 0 <=
                     Znth (boundary - 1) values 0).
  { replace (boundary - 1) with j by lia. lia. }
  assert (Hcount : Zlength (filter (fun x => x <? Znth i values 0 -
                            Znth j values 0) values) = n - boundary).
  { apply (sale_count_below_boundary values n boundary _ Hlen
      ltac:(lia) PreH23 Hfrontier).
    intros x Hx. specialize (PreH30 x Hx). lia. }
  pose proof (sale_accumulate_bad_term values fs gs ps n m i j
    boundary r bad Hlen PreH24 PreH26 PreH25 PreH7 PreH12 PreH13 PreH9 PreH10
    PreH1 ltac:(lia) PreH15 PreH4 ltac:(lia) ltac:(lia) Hcount PreH16 PreH27)
    as [[HrangeLow HrangeHigh] Hupdate].
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: first [assumption | intros x Hx; replace (j + 1 - 1) with j by lia;
                 exact (PreH30 x Hx) | lia].
Qed.

End SaleFirstBoundaryCase.

Section SaleSecondBoundaryCase.
Local Open Scope Z_scope.

Lemma proof_of_sale_count_entail_wit_13_2 : sale_count_entail_wit_13_2.
Proof.
  unfold sale_count_entail_wit_13_2. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  assert (Hlen : Zlength values = n) by lia.
  assert (Hfrontier : Znth i values 0 - Znth j values 0 <=
                     Znth (boundary - 1) values 0) by lia.
  assert (Hcount : Zlength (filter (fun x => x <? Znth i values 0 -
                            Znth j values 0) values) = n - boundary).
  { apply (sale_count_below_boundary values n boundary _ Hlen
      ltac:(lia) PreH24 Hfrontier).
    intros x Hx. specialize (PreH31 x Hx). lia. }
  pose proof (sale_accumulate_bad_term values fs gs ps n m i j
    boundary r bad Hlen PreH25 PreH27 PreH26 PreH8 PreH13 PreH14 PreH10 PreH11
    PreH1 ltac:(lia) PreH16 PreH5 ltac:(lia) ltac:(lia) Hcount PreH17 PreH28)
    as [[HrangeLow HrangeHigh] Hupdate].
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: first [assumption | intros x Hx; replace (j + 1 - 1) with j by lia;
                 exact (PreH31 x Hx) | lia].
Qed.

End SaleSecondBoundaryCase.

Lemma proof_of_sale_count_entail_wit_13_3 : sale_count_entail_wit_13_3.
Proof.
  unfold sale_count_entail_wit_13_3. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    * intro x; intro Hx. replace (j + 1 - 1) with j by lia. exact (PreH30 x Hx).
    * symmetry.
      rewrite sale_bad_prefix_succ by lia.
      rewrite sale_bad_term_zero_range by (right; lia).
      rewrite <- PreH27.
      replace (bad + 0) with bad by ring.
      rewrite Z.mod_small by lia.
      reflexivity.
Qed.

Lemma proof_of_sale_count_entail_wit_13_4 : sale_count_entail_wit_13_4.
Proof.
  unfold sale_count_entail_wit_13_4. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    * intro x; intro Hx. replace (j + 1 - 1) with j by lia. exact (PreH31 x Hx).
    * symmetry.
      rewrite sale_bad_prefix_succ by lia.
      rewrite sale_bad_term_zero_range by (right; lia).
      rewrite <- PreH28.
      replace (bad + 0) with bad by ring.
      rewrite Z.mod_small by lia.
      reflexivity.
Qed.

Lemma proof_of_sale_count_entail_wit_13_5 : sale_count_entail_wit_13_5.
Proof.
  unfold sale_count_entail_wit_13_5. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    2: {
      symmetry.
    rewrite sale_bad_prefix_succ by lia.
    rewrite sale_bad_term_zero_value_ge by exact PreH1.
    rewrite <- PreH27.
    replace (bad + 0) with bad by ring.
    rewrite Z.mod_small by lia.
    reflexivity. }
    intros x Hx. replace (j + 1 - 1) with j by lia.
    assert (Hlength : j < Zlength values).
    { destruct (Z_lt_ge_dec j (Zlength values)) as [Hlt | Hge]; [exact Hlt |].
      pose proof (PreH19 j ltac:(lia)) as Hpos.
      unfold Znth in Hpos. rewrite nth_overflow in Hpos by
        (rewrite Zlength_correct in Hge; lia). lia. }
    pose proof (decreasing_Znth__count_semantics values (j-1) j PreH23
      ltac:(lia) ltac:(lia) ltac:(lia)).
    specialize (PreH28 x Hx). lia.
Qed.

Lemma proof_of_sale_count_entail_wit_13_6 : sale_count_entail_wit_13_6.
Proof.
  unfold sale_count_entail_wit_13_6. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    2: {
      symmetry.
    rewrite sale_bad_prefix_succ by lia.
    rewrite sale_bad_term_zero_two_ge by exact PreH1.
    rewrite <- PreH28.
    replace (bad + 0) with bad by ring.
    rewrite Z.mod_small by lia.
    reflexivity. }
    intros x Hx. replace (j + 1 - 1) with j by lia.
    assert (Hlength : j < Zlength values).
    { destruct (Z_lt_ge_dec j (Zlength values)) as [Hlt | Hge]; [exact Hlt |].
      pose proof (PreH20 j ltac:(lia)) as Hpos.
      unfold Znth in Hpos. rewrite nth_overflow in Hpos by
        (rewrite Zlength_correct in Hge; lia). lia. }
    pose proof (decreasing_Znth__count_semantics values (j-1) j PreH24
      ltac:(lia) ltac:(lia) ltac:(lia)).
    specialize (PreH29 x Hx). lia.
Qed.

Lemma proof_of_sale_count_entail_wit_14_1 : sale_count_entail_wit_14_1.
Proof.
  unfold sale_count_entail_wit_14_1. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  assert (Hlen : Zlength values = n) by lia.
  assert (HjEq : j = n) by lia.
  assert (Hfinish : sale_bad_prefix values m i j =
      sale_bad_prefix values m (i+1) ((i+1)+1)).
  { unfold sale_bad_prefix.
    rewrite Hlen, HjEq.
    rewrite (sale_Zrange_extend_right 0 i) by lia.
    replace ((i+1)+1) with (i+2) by ring.
    rewrite (sale_Zrange_empty (i+2)).
    rewrite map_app.
    rewrite AUXLib.ListLib.sum_app.
    simpl.
    f_equal; ring. }
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      first
      [ exact PreH2
      | exact PreH3
      | exact PreH4
      | exact PreH5
      | exact PreH15
      | exact PreH16
      | exact PreH17
      | exact PreH18
      | exact PreH19
      | exact PreH20
      | exact PreH21
      | exact PreH22
      | exact PreH23
      | exact PreH24
      | exact PreH25
      | lia
      | (rewrite <- Hfinish; exact PreH26) ].
Qed.

Lemma proof_of_sale_count_entail_wit_14_2 : sale_count_entail_wit_14_2.
Proof.
  unfold sale_count_entail_wit_14_2. right.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    symmetry.
    replace ((i + 1) + 1) with (i + 2) by ring.
    rewrite sale_bad_prefix_next_row_invalid by lia.
    rewrite <- PreH20.
    reflexivity.
Qed.

Section SaleReturnProof.
Local Open Scope Z_scope.

Lemma proof_of_sale_count_return_wit_1 : sale_count_return_wit_1.
Proof.
  unfold sale_count_return_wit_1. left.
  pre_process_default.
  prop_apply (IntArray.full_Zlength a n values). Intros.
  assert (Hlen : Zlength values = n) by lia.
  assert (Hbad : bad = sale_bad_prefix values m n (n + 1)).
  { replace i with n in PreH19 by lia. exact PreH19. }
  assert (Hn : 0 <= n <= 5000) by lia.
  assert (Hm : 0 <= m) by lia.
  pose proof (sale_failed_price_count_exact original values n m
    PreH10 Hlen Hn Hm PreH15 PreH11) as Hcount.
  pose proof (sale_finished_value_from_bad_count original values ps
    n m bad PreH10 Hlen ltac:(lia) PreH17 ltac:(lia) Hbad Hcount) as Hspec.
  assert (Hnonneg : 0 <= Znth n ps 0 + 998244353 - bad).
  { pose proof (PreH14 n ltac:(lia)). lia. }
  pose proof (sale_rem_bound _ 998244353 Hnonneg ltac:(lia)) as [Hlow Hhigh].
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

End SaleReturnProof.

Lemma proof_of_sale_count_partial_solve_wit_14_pure : sale_count_partial_solve_wit_14_pure.
Proof.
  unfold sale_count_partial_solve_wit_14_pure. left.
  pre_process_default.
  assert (Hfac : 0 <= Znth n fs 0 < 998244353) by (apply PreH10; lia).
  destruct Hfac as [Hfac0 Hfaclt].
  split_pures; dump_pre_spatial.
  all: first [assumption | reflexivity | lia | int_auto].
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_sale_power_safety_wit_1 : sale_power_safety_wit_1.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_2 : sale_power_safety_wit_2.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_3 : sale_power_safety_wit_3.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_4 : sale_power_safety_wit_4.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_5 : sale_power_safety_wit_5.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_6 : sale_power_safety_wit_6.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_7 : sale_power_safety_wit_7.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_8 : sale_power_safety_wit_8.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_9 : sale_power_safety_wit_9.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_10 : sale_power_safety_wit_10.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_11 : sale_power_safety_wit_11.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_12 : sale_power_safety_wit_12.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_13 : sale_power_safety_wit_13.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_14 : sale_power_safety_wit_14.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_15 : sale_power_safety_wit_15.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_16 : sale_power_safety_wit_16.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_17 : sale_power_safety_wit_17.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_power_safety_wit_18 : sale_power_safety_wit_18.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_1 : sale_count_safety_wit_1.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_2 : sale_count_safety_wit_2.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_3 : sale_count_safety_wit_3.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_4 : sale_count_safety_wit_4.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_5 : sale_count_safety_wit_5.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_6 : sale_count_safety_wit_6.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_7 : sale_count_safety_wit_7.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_8 : sale_count_safety_wit_8.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_9 : sale_count_safety_wit_9.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_10 : sale_count_safety_wit_10.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_11 : sale_count_safety_wit_11.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_12 : sale_count_safety_wit_12.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_13 : sale_count_safety_wit_13.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_14 : sale_count_safety_wit_14.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_15 : sale_count_safety_wit_15.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_17 : sale_count_safety_wit_17.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_18 : sale_count_safety_wit_18.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_19 : sale_count_safety_wit_19.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_20 : sale_count_safety_wit_20.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_22 : sale_count_safety_wit_22.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_23 : sale_count_safety_wit_23.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_24 : sale_count_safety_wit_24.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_25 : sale_count_safety_wit_25.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_26 : sale_count_safety_wit_26.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_27 : sale_count_safety_wit_27.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_28 : sale_count_safety_wit_28.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_29 : sale_count_safety_wit_29.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_30 : sale_count_safety_wit_30.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_31 : sale_count_safety_wit_31.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_32 : sale_count_safety_wit_32.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_34 : sale_count_safety_wit_34.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_35 : sale_count_safety_wit_35.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_36 : sale_count_safety_wit_36.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_37 : sale_count_safety_wit_37.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_38 : sale_count_safety_wit_38.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_39 : sale_count_safety_wit_39.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_40 : sale_count_safety_wit_40.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_41 : sale_count_safety_wit_41.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_42 : sale_count_safety_wit_42.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_43 : sale_count_safety_wit_43.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_44 : sale_count_safety_wit_44.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_46 : sale_count_safety_wit_46.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_47 : sale_count_safety_wit_47.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_48 : sale_count_safety_wit_48.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_50 : sale_count_safety_wit_50.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_51 : sale_count_safety_wit_51.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_52 : sale_count_safety_wit_52.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_53 : sale_count_safety_wit_53.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_54 : sale_count_safety_wit_54.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_55 : sale_count_safety_wit_55.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_56 : sale_count_safety_wit_56.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_57 : sale_count_safety_wit_57.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_58 : sale_count_safety_wit_58.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_60 : sale_count_safety_wit_60.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_61 : sale_count_safety_wit_61.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_62 : sale_count_safety_wit_62.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_63 : sale_count_safety_wit_63.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_65 : sale_count_safety_wit_65.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_66 : sale_count_safety_wit_66.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_67 : sale_count_safety_wit_67.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_68 : sale_count_safety_wit_68.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_70 : sale_count_safety_wit_70.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_71 : sale_count_safety_wit_71.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_72 : sale_count_safety_wit_72.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_73 : sale_count_safety_wit_73.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_74 : sale_count_safety_wit_74.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_76 : sale_count_safety_wit_76.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_77 : sale_count_safety_wit_77.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_78 : sale_count_safety_wit_78.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_79 : sale_count_safety_wit_79.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_80 : sale_count_safety_wit_80.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_82 : sale_count_safety_wit_82.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_83 : sale_count_safety_wit_83.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_84 : sale_count_safety_wit_84.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_86 : sale_count_safety_wit_86.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_87 : sale_count_safety_wit_87.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_88 : sale_count_safety_wit_88.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_90 : sale_count_safety_wit_90.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_91 : sale_count_safety_wit_91.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_93 : sale_count_safety_wit_93.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_94 : sale_count_safety_wit_94.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_95 : sale_count_safety_wit_95.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_96 : sale_count_safety_wit_96.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_97 : sale_count_safety_wit_97.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_98 : sale_count_safety_wit_98.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_99 : sale_count_safety_wit_99.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_100 : sale_count_safety_wit_100.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_101 : sale_count_safety_wit_101.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_102 : sale_count_safety_wit_102.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_103 : sale_count_safety_wit_103.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_104 : sale_count_safety_wit_104.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_105 : sale_count_safety_wit_105.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_106 : sale_count_safety_wit_106.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_107 : sale_count_safety_wit_107.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_108 : sale_count_safety_wit_108.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_109 : sale_count_safety_wit_109.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_110 : sale_count_safety_wit_110.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_113 : sale_count_safety_wit_113.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_safety_wit_114 : sale_count_safety_wit_114.
Proof.
  LLM_pre_process ltac:(first [assumption | reflexivity | lia | nia | int_auto]).
Qed.

Lemma proof_of_sale_count_entail_wit_3_1 : sale_count_entail_wit_3_1.
Proof.
  pre_process_default.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: try first [assumption | reflexivity | lia | nia | int_auto].
    destruct (Z.eq_dec x q) as [Hxq|Hxq];
      [subst; lia |
       assert (Hzn : Znth x values 0 <= Znth pick values 0) by
         (apply PreH17; split; [exact H | lia]); lia].
Qed.

Lemma proof_of_sale_count_entail_wit_3_2 : sale_count_entail_wit_3_2.
Proof.
  pre_process_default.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: try first [assumption | reflexivity | lia | nia | int_auto].
    destruct (Z.eq_dec x q) as [Hxq|Hxq];
      [subst; apply PreH1 | apply PreH17; split; [exact H | lia]].
Qed.

Lemma proof_of_sale_count_entail_wit_12 : sale_count_entail_wit_12.
Proof.
  pre_process_default.
  Exists values fs gs ps.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: try first [assumption | reflexivity | lia | nia | int_auto].
    destruct (Z.eq_dec x (boundary - 1)) as [Hxb|Hxb];
      [subst; apply PreH1 | apply PreH30; split; [lia | lia]].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_1 : sale_count_partial_solve_wit_1.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a q n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_2 : sale_count_partial_solve_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a pick n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_3 : sale_count_partial_solve_wit_3.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a s n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_4 : sale_count_partial_solve_wit_4.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a pick n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_5 : sale_count_partial_solve_wit_5.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a s n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (a + s * sizeof(INT)) (Znth s values 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_6 : sale_count_partial_solve_wit_6.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a pick n (replace_Znth (s) ((Znth pick values 0)) (values)) 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (a + pick * sizeof(INT)) (Znth pick (replace_Znth (s) ((Znth pick values 0)) (values)) 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_7 : sale_count_partial_solve_wit_7.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac 0 (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (fac + 0 * sizeof(INT)) (Znth 0 fs 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_8 : sale_count_partial_solve_wit_8.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power 0 (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (power + 0 * sizeof(INT)) (Znth 0 ps 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_9 : sale_count_partial_solve_wit_9.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac (t - 1 ) (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_10 : sale_count_partial_solve_wit_10.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac t (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (fac + t * sizeof(INT)) (Znth t fs 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_11 : sale_count_partial_solve_wit_11.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power (t - 1 ) (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_12 : sale_count_partial_solve_wit_12.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power t (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (power + t * sizeof(INT)) (Znth t ps 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_13 : sale_count_partial_solve_wit_13.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac n (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_14 : sale_count_partial_solve_wit_14.
Proof.
  intro pure14.
  pre_process_default.
  assert (Hfac : 0 <= Znth n fs 0 < 998244353) by (apply PreH10; lia).
  destruct Hfac as [Hfac0 Hfaclt].
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial.
    all: first [assumption | reflexivity | lia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_15 : sale_count_partial_solve_wit_15.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac n (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (invfac + n * sizeof(INT)) (Znth n gs 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_16 : sale_count_partial_solve_wit_16.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac u (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_17 : sale_count_partial_solve_wit_17.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac (u - 1 ) (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + sep_apply (store_int_undef_store_int (invfac + (u - 1 ) * sizeof(INT)) (Znth (u - 1 ) gs 0)).
      cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_18 : sale_count_partial_solve_wit_18.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a i n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_19 : sale_count_partial_solve_wit_19.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a j n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_20 : sale_count_partial_solve_wit_20.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a j n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_21 : sale_count_partial_solve_wit_21.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a i n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_22 : sale_count_partial_solve_wit_22.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a (boundary - 1 ) n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_23 : sale_count_partial_solve_wit_23.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a j n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_24 : sale_count_partial_solve_wit_24.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i a i n values 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_25 : sale_count_partial_solve_wit_25.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac (j - 1 ) (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_26 : sale_count_partial_solve_wit_26.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac r (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_27 : sale_count_partial_solve_wit_27.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i fac (j - 1 ) (n + 1 ) fs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_28 : sale_count_partial_solve_wit_28.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac r (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_29 : sale_count_partial_solve_wit_29.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac ((j - 1 ) - r ) (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_30 : sale_count_partial_solve_wit_30.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i invfac ((j - 1 ) - r ) (n + 1 ) gs 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_31 : sale_count_partial_solve_wit_31.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power (n - boundary ) (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_32 : sale_count_partial_solve_wit_32.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power (n - boundary ) (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

Lemma proof_of_sale_count_partial_solve_wit_33 : sale_count_partial_solve_wit_33.
Proof.
  pre_process_default.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i power n (n + 1 ) ps 0).
  - dump_pre_spatial; try lia; try nia; try int_auto.
  - split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial;
        first [assumption | reflexivity | lia | nia | int_auto].
Qed.

End CheckedAutomaticObligations.
