From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.


Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_div_qr_proof_manual1.

Require Import SimpleC.EE.Applications_human.gmp.minigmp.mpz_div_qr_proof_manual2.

From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_div_qr_c_program.

(* Proof stage 3. *)
Lemma proof_of_mpz_div_qr_entail_wit_40_1_nonalias_q_rem : mpz_div_qr_entail_wit_40_1_nonalias_q_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qtr rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH42.
    - exact PreH34.
    - exact PreH36.
    - exact PreH39.
    - exact PreH35.
    - exact PreH8.
    - exact PreH9.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH19.
    - exact PreH20. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qtr rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  Exists qtr rtr.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 qtr).
    2: { assumption. }
    sep_apply
      (store_Z_to_optional_store_Z_nonzero r0 rtr).
    2: { assumption. }
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tq" )) tq).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    repeat cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_40_2_nonalias_noq_rem : mpz_div_qr_entail_wit_40_2_nonalias_noq_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  pose proof
    (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH11) as Hqbound.
  assert (Hqv_nonneg : 0 <= qv) by lia.
  set (qout := if Z_lt_dec qs 0 then - qv else qv).
  assert (Hqsign : same_sign_or_zero qout qs).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia.
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia. }
  assert (Hqabs : Zabs qout = qv).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - rewrite Z.abs_opp, Z.abs_eq; lia.
    - rewrite Z.abs_eq; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qout rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH39.
    - exact PreH31.
    - exact PreH33.
    - exact PreH36.
    - exact PreH32.
    - exact Hqsign.
    - exact Hqabs.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH17.
    - exact PreH18. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qout rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  subst q0.
  Exists qout rtr.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero r0 rtr).
    2: { assumption. }
    normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_int_undef_store_int (&( "qn" )) qn).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    repeat cancel.
    apply emp_to_optional_store_Z_null.
    reflexivity.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_40_3_nonalias_q_rem : mpz_div_qr_entail_wit_40_3_nonalias_q_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qtr rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH42.
    - exact PreH34.
    - exact PreH36.
    - exact PreH39.
    - exact PreH35.
    - exact PreH8.
    - exact PreH9.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH19.
    - exact PreH20. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qtr rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  subst r0.
  Exists qtr rtr.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 qtr).
    2: { assumption. }
    normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tq" )) tq).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    repeat cancel.
    apply emp_to_optional_store_Z_null.
    reflexivity.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_40_4_nonalias_noq_rem : mpz_div_qr_entail_wit_40_4_nonalias_noq_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  pose proof
    (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH11) as Hqbound.
  assert (Hqv_nonneg : 0 <= qv) by lia.
  set (qout := if Z_lt_dec qs 0 then - qv else qv).
  assert (Hqsign : same_sign_or_zero qout qs).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia.
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia. }
  assert (Hqabs : Zabs qout = qv).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - rewrite Z.abs_opp, Z.abs_eq; lia.
    - rewrite Z.abs_eq; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qout rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH39.
    - exact PreH31.
    - exact PreH33.
    - exact PreH36.
    - exact PreH32.
    - exact Hqsign.
    - exact Hqabs.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH17.
    - exact PreH18. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qout rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  subst q0.
  subst r0.
  Exists qout rtr.
  split_pure_spatial.
  - normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_int_undef_store_int (&( "qn" )) qn).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    repeat cancel.
    sep_apply_right
      (emp_to_optional_store_Z_null 0 qout eq_refl).
    sep_apply_right
      (emp_to_optional_store_Z_null 0 rtr eq_refl).
    normalize.
    cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_41_1_r_eq_n_q_rem : mpz_div_qr_entail_wit_41_1_r_eq_n_q_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  subst r0.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qtr rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH44.
    - exact PreH36.
    - exact PreH38.
    - exact PreH41.
    - exact PreH37.
    - exact PreH8.
    - exact PreH9.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH19.
    - exact PreH20. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qtr rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  Exists qtr rtr.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 qtr).
    2: { assumption. }
    normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tq" )) tq).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; reflexivity.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_41_2_r_eq_n_noq_rem : mpz_div_qr_entail_wit_41_2_r_eq_n_noq_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  subst r0.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  pose proof
    (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH11) as Hqbound.
  assert (Hqv_nonneg : 0 <= qv) by lia.
  set (qout := if Z_lt_dec qs 0 then - qv else qv).
  assert (Hqsign : same_sign_or_zero qout qs).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia.
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia. }
  assert (Hqabs : Zabs qout = qv).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - rewrite Z.abs_opp, Z.abs_eq; lia.
    - rewrite Z.abs_eq; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qout rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH41.
    - exact PreH33.
    - exact PreH35.
    - exact PreH38.
    - exact PreH34.
    - exact Hqsign.
    - exact Hqabs.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH17.
    - exact PreH18. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qout rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  subst q0.
  Exists qout rtr.
  split_pure_spatial.
  - normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_int_undef_store_int (&( "qn" )) qn).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    repeat cancel.
    apply emp_to_optional_store_Z_null.
    reflexivity.
  - split_pures; dump_pre_spatial; try assumption; reflexivity.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_42_1_r_eq_n_read0_q_rem : mpz_div_qr_entail_wit_42_1_r_eq_n_read0_q_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  subst r0.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  assert (Hzn_nonzero : zn <> 0) by assumption.
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qtr rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH45.
    - exact Hzn_nonzero.
    - exact PreH39.
    - exact PreH42.
    - exact PreH38.
    - exact PreH8.
    - exact PreH9.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH19.
    - exact PreH20. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qtr rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  Exists qtr rtr.
  split_pure_spatial.
  - sep_apply
      (store_Z_to_optional_store_Z_nonzero q0 qtr).
    2: { assumption. }
    normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tq" )) tq).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; reflexivity.
Qed.

Lemma proof_of_mpz_div_qr_entail_wit_42_2_r_eq_n_read0_noq_rem : mpz_div_qr_entail_wit_42_2_r_eq_n_read0_noq_rem.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst zd_g.
  subst r0.
  assert (Habsdiv :
    Zabs zn = qv * Zabs zd + rv) by lia.
  assert (Hmod : rv = Zabs zn mod Zabs zd).
  { apply Z.mod_unique with (q := qv); lia. }
  assert (Hrabs : Zabs rtr = rv).
  { rewrite Z.rem_mod_nonneg in PreH4 by lia; lia. }
  assert (Hzn_nonzero : zn <> 0) by assumption.
  pose proof
    (list_to_Z_bound UINT_MOD UINT_MOD_pos l_q PreH11) as Hqbound.
  assert (Hqv_nonneg : 0 <= qv) by lia.
  set (qout := if Z_lt_dec qs 0 then - qv else qv).
  assert (Hqsign : same_sign_or_zero qout qs).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia.
    - unfold same_sign_or_zero, same_sign.
      destruct (Z.eq_dec qv 0); lia. }
  assert (Hqabs : Zabs qout = qv).
  { unfold qout.
    destruct (Z_lt_dec qs 0) as [Hqs | Hqs].
    - rewrite Z.abs_opp, Z.abs_eq; lia.
    - rewrite Z.abs_eq; lia. }
  assert (Htrunc :
    mpz_div_qr_math_trunc
      mode0 zn zd qout rtr).
  { eapply mpz_div_qr_math_from_abs_trunc_signs
      with (qv := qv) (rv := rv) (ns := tr_size)
           (ds := d_size) (qs := qs).
    - unfold GMP_DIV_TRUNC; lia.
    - exact PreH42.
    - exact Hzn_nonzero.
    - exact PreH36.
    - exact PreH39.
    - exact PreH35.
    - exact Hqsign.
    - exact Hqabs.
    - exact PreH3.
    - exact Hrabs.
    - exact Habsdiv.
    - exact PreH17.
    - exact PreH18. }
  assert (Hmath :
    mpz_div_qr_math mode0 zn zd qout rtr).
  { unfold mpz_div_qr_math; left; exact Htrunc. }
  subst q0.
  Exists qout rtr.
  split_pure_spatial.
  - normalize.
    sep_apply
      (store_int_undef_store_int (&( "ns" )) tr_size).
    sep_apply
      (store_ptr_undef_store_ptr (&( "np" )) np).
    sep_apply
      (store_ptr_undef_store_ptr (&( "tr" )) tr).
    sep_apply
      (store_int_undef_store_int (&( "nn" )) nn_g).
    sep_apply
      (store_int_undef_store_int (&( "dn" )) dn_g).
    sep_apply
      (store_ptr_undef_store_ptr (&( "qp" )) qp).
    sep_apply
      (store_int_undef_store_int (&( "qn" )) qn).
    sep_apply
      (store_int_undef_store_int (&( "ds" )) d_size).
    sep_apply
      (store_int_undef_store_int (&( "qs" )) qs).
    repeat cancel.
    apply emp_to_optional_store_Z_null.
    reflexivity.
  - split_pures; dump_pre_spatial; try assumption; reflexivity.
Qed.
