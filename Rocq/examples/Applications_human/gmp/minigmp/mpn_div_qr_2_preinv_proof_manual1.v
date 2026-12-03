Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_2_preinv_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_2_preinv_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_1_1 : mpn_div_qr_2_preinv_entail_wit_1_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_div_inverse, div_inverse_store.
  Intros shift d1 d0 di.
  Exists shift d1 d0 di.
  rewrite PreH1, PreH2, PreH3, PreH4.
  split_pure_spatial.
  - cancel ((&("nn")) # Int |-> nn).
    cancel ((&("qp")) # Ptr |-> qp).
    cancel ((&("np")) # Ptr |-> np).
    cancel ((&("inv")) # Ptr |-> inv).
    cancel (UIntArray.undef_full qp (nn - 1)).
    cancel (UIntArray.full np nn l_np).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"di") # UInt |-> di).
  - unfold gmp_div_inverse_valid, div_inverse_den in H.
    destruct H as [Hdn [Hdpos [Hshift [Hd1 [Hd0 [Hdi [Hsmall [Hrepr [Hhalf [Hlo Hhi]]]]]]]]]].
    destruct Hrepr as [[Hbad _] | [Hdn_gt Hrepr]]; [lia|].
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    change (2 - 2) with 0 in Hrepr.
    rewrite Z.pow_0_r in Hrepr.
    rewrite Z.div_1_r in Hrepr.
    split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_1_2 : mpn_div_qr_2_preinv_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_div_inverse, div_inverse_store.
  Intros shift d1 d0 di.
  Exists shift d1 d0 di.
  rewrite PreH1, PreH2, PreH3, PreH4.
  split_pure_spatial.
  - cancel ((&("nn")) # Int |-> nn).
    cancel ((&("qp")) # Ptr |-> qp).
    cancel ((&("np")) # Ptr |-> np).
    cancel ((&("inv")) # Ptr |-> inv).
    cancel (UIntArray.full np nn l_np).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0).
    cancel (&(inv # "gmp_div_inverse" ->ₛ"di") # UInt |-> di).
  - unfold gmp_div_inverse_valid, div_inverse_den in H.
    destruct H as [Hdn [Hdpos [Hshift [Hd1 [Hd0 [Hdi [Hsmall [Hrepr [Hhalf [Hlo Hhi]]]]]]]]]].
    destruct Hrepr as [[Hbad _] | [Hdn_gt Hrepr]]; [lia|].
    destruct (Z.eq_dec 2 1) as [Heq|Hneq]; [lia|].
    change (2 - 2) with 0 in Hrepr.
    rewrite Z.pow_0_r in Hrepr.
    rewrite Z.div_1_r in Hrepr.
    split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_2_1 : mpn_div_qr_2_preinv_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hretval_nonneg : 0 <= retval).
  {
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH2) as [Hout_nonneg Hout_lt].
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_np PreH20) as [Hnp_nonneg Hnp_lt].
    rewrite PreH1 in Hout_lt.
    set (P := UINT_MOD ^ nn0) in *.
    set (S := 2 ^ shift_orig) in *.
    set (A := list_to_Z UINT_MOD l_np) in *.
    set (B := list_to_Z UINT_MOD l_out) in *.
    assert (HU : 0 < P) by (subst P; apply Z.pow_pos_nonneg; [exact UINT_MOD_pos | lia]).
    assert (HS : 0 < S) by (subst S; apply Z.pow_pos_nonneg; lia).
    assert (Hnotneg : ~ retval < 0).
    {
      intro Hneg.
      assert (Hle : retval <= -1) by lia.
      assert (Hmul : retval * P <= -1 * P) by (apply Z.mul_le_mono_nonneg_r; lia).
      replace (-1 * P) with (- P) in Hmul by ring.
      assert (Hlhs_neg : B + retval * P < P + (- P))
        by (apply Z.add_lt_le_mono; [exact Hout_lt | exact Hmul]).
      replace (P + - P) with 0 in Hlhs_neg by ring.
      assert (Hrhs_nonneg : 0 <= A * S) by (apply Z.mul_nonneg_nonneg; lia).
      rewrite PreH3 in Hlhs_neg.
      lia.
    }
    lia.
  }
  assert (Hretval_lt_S : retval < 2 ^ shift_orig).
  {
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH2) as [Hout_nonneg Hout_lt].
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_np PreH20) as [Hnp_nonneg Hnp_lt].
    rewrite PreH1 in Hout_lt.
    rewrite PreH19 in Hnp_lt.
    set (P := UINT_MOD ^ nn0) in *.
    set (S := 2 ^ shift_orig) in *.
    set (A := list_to_Z UINT_MOD l_np) in *.
    set (B := list_to_Z UINT_MOD l_out) in *.
    assert (HU : 0 < P) by (subst P; apply Z.pow_pos_nonneg; [exact UINT_MOD_pos | lia]).
    assert (HS : 0 < S) by (subst S; apply Z.pow_pos_nonneg; lia).
    assert (HretP_le : retval * P <= A * S) by (rewrite <- PreH3; lia).
    assert (HAS_lt : A * S < P * S)
      by (apply (proj1 (Z.mul_lt_mono_pos_r S A P HS)); exact Hnp_lt).
    apply (proj2 (Z.mul_lt_mono_pos_r P retval S HU)).
    replace (S * P) with (P * S) by ring.
    eapply Z.le_lt_trans; [exact HretP_le | exact HAS_lt].
  }
  assert (Hretval_lt_d1 : retval < d1_orig).
  {
    assert (Hpow_le : 2 ^ shift_orig <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
    assert (Hhalf_le : 2 ^ 31 <= d1_orig).
    {
      change (2 ^ 31) with 2147483648.
      change UINT_MOD with 4294967296 in PreH11.
      change (4294967296 ÷ 2) with 2147483648 in PreH11.
      exact PreH11.
    }
    lia.
  }
  assert (Htop_bound : 0 <= Znth (nn0 - 1) l_out 0 <= UINT_MAX).
  {
    pose proof (list_within_bound_Znth_bound UINT_MOD l_out (nn0 - 1)) as Hbound.
    specialize (Hbound ltac:(rewrite PreH1; lia) PreH2).
    change UINT_MOD with 4294967296 in Hbound.
    change UINT_MAX with 4294967295.
    lia.
  }
  assert (Hretval_uint : retval <= UINT_MAX) by (change UINT_MAX with 4294967295; lia).
  assert (Hrem_nonneg : 0 <= retval * UINT_MOD + Znth (nn0 - 1) l_out 0).
  {
    apply Z.add_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + exact Hretval_nonneg.
      + change UINT_MOD with 4294967296; lia.
    - lia.
  }
  assert (Hrem_lt : retval * UINT_MOD + Znth (nn0 - 1) l_out 0 < d1_orig * UINT_MOD + d0_orig).
  {
    change UINT_MOD with 4294967296.
    change UINT_MAX with 4294967295 in Htop_bound.
    lia.
  }
  Exists l_out (@nil Z) 0 (retval * UINT_MOD + Znth (nn0 - 1) l_out 0) retval.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.undef_full_to_undef_seg qp0 (nn0 - 1)).
    replace (nn0 - 2 + 1) with (nn0 - 1) by ring.
    rewrite (UIntArray.seg_empty qp0 (nn0 - 1) (nn0 - 1)).
    cancel (UIntArray.full np0 nn0 l_out).
    cancel (UIntArray.undef_seg qp0 0 (nn0 - 1)).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
    cancel.
    Intros.
    repeat cancel.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; reflexivity.
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_nil; lia.
    + replace (nn0 - 2 + 1) with (nn0 - 1) by ring;
      assert (Hsub : sublist (nn0 - 1) nn0 l_out =
                     Znth (nn0 - 1) l_out 0 :: nil)
        by (replace (sublist (nn0 - 1) nn0 l_out)
              with (sublist (nn0 - 1) (nn0 - 1 + 1) l_out)
              by (f_equal; ring);
            apply sublist_single; rewrite PreH1; lia);
      replace (nn0 - (nn0 - 1)) with 1 by ring;
      change (UINT_MOD ^ 1) with UINT_MOD;
      rewrite Hsub; simpl; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_2_2 : mpn_div_qr_2_preinv_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hretval_nonneg : 0 <= retval).
  {
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH2) as [Hout_nonneg Hout_lt].
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_np PreH20) as [Hnp_nonneg Hnp_lt].
    rewrite PreH1 in Hout_lt.
    set (P := UINT_MOD ^ nn0) in *.
    set (S := 2 ^ shift_orig) in *.
    set (A := list_to_Z UINT_MOD l_np) in *.
    set (B := list_to_Z UINT_MOD l_out) in *.
    assert (HU : 0 < P) by (subst P; apply Z.pow_pos_nonneg; [exact UINT_MOD_pos | lia]).
    assert (HS : 0 < S) by (subst S; apply Z.pow_pos_nonneg; lia).
    assert (Hnotneg : ~ retval < 0).
    {
      intro Hneg.
      assert (Hle : retval <= -1) by lia.
      assert (Hmul : retval * P <= -1 * P) by (apply Z.mul_le_mono_nonneg_r; lia).
      replace (-1 * P) with (- P) in Hmul by ring.
      assert (Hlhs_neg : B + retval * P < P + (- P))
        by (apply Z.add_lt_le_mono; [exact Hout_lt | exact Hmul]).
      replace (P + - P) with 0 in Hlhs_neg by ring.
      assert (Hrhs_nonneg : 0 <= A * S) by (apply Z.mul_nonneg_nonneg; lia).
      rewrite PreH3 in Hlhs_neg.
      lia.
    }
    lia.
  }
  assert (Hretval_lt_S : retval < 2 ^ shift_orig).
  {
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_out PreH2) as [Hout_nonneg Hout_lt].
    pose proof (list_to_Z_bound UINT_MOD UINT_MOD_pos l_np PreH20) as [Hnp_nonneg Hnp_lt].
    rewrite PreH1 in Hout_lt.
    rewrite PreH19 in Hnp_lt.
    set (P := UINT_MOD ^ nn0) in *.
    set (S := 2 ^ shift_orig) in *.
    set (A := list_to_Z UINT_MOD l_np) in *.
    set (B := list_to_Z UINT_MOD l_out) in *.
    assert (HU : 0 < P) by (subst P; apply Z.pow_pos_nonneg; [exact UINT_MOD_pos | lia]).
    assert (HS : 0 < S) by (subst S; apply Z.pow_pos_nonneg; lia).
    assert (HretP_le : retval * P <= A * S) by (rewrite <- PreH3; lia).
    assert (HAS_lt : A * S < P * S)
      by (apply (proj1 (Z.mul_lt_mono_pos_r S A P HS)); exact Hnp_lt).
    apply (proj2 (Z.mul_lt_mono_pos_r P retval S HU)).
    replace (S * P) with (P * S) by ring.
    eapply Z.le_lt_trans; [exact HretP_le | exact HAS_lt].
  }
  assert (Hretval_lt_d1 : retval < d1_orig).
  {
    assert (Hpow_le : 2 ^ shift_orig <= 2 ^ 31) by (apply Z.pow_le_mono_r; lia).
    assert (Hhalf_le : 2 ^ 31 <= d1_orig).
    {
      change (2 ^ 31) with 2147483648.
      change UINT_MOD with 4294967296 in PreH11.
      change (4294967296 ÷ 2) with 2147483648 in PreH11.
      exact PreH11.
    }
    lia.
  }
  assert (Htop_bound : 0 <= Znth (nn0 - 1) l_out 0 <= UINT_MAX).
  {
    pose proof (list_within_bound_Znth_bound UINT_MOD l_out (nn0 - 1)) as Hbound.
    specialize (Hbound ltac:(rewrite PreH1; lia) PreH2).
    change UINT_MOD with 4294967296 in Hbound.
    change UINT_MAX with 4294967295.
    lia.
  }
  assert (Hretval_uint : retval <= UINT_MAX) by (change UINT_MAX with 4294967295; lia).
  assert (Hrem_nonneg : 0 <= retval * UINT_MOD + Znth (nn0 - 1) l_out 0).
  {
    apply Z.add_nonneg_nonneg.
    - apply Z.mul_nonneg_nonneg.
      + exact Hretval_nonneg.
      + change UINT_MOD with 4294967296; lia.
    - lia.
  }
  assert (Hrem_lt : retval * UINT_MOD + Znth (nn0 - 1) l_out 0 < d1_orig * UINT_MOD + d0_orig).
  {
    change UINT_MOD with 4294967296.
    change UINT_MAX with 4294967295 in Htop_bound.
    lia.
  }
  Exists l_out (@nil Z) 0 (retval * UINT_MOD + Znth (nn0 - 1) l_out 0) retval.
  split_pure_spatial.
  -
    cancel (UIntArray.full np0 nn0 l_out).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_nil; lia.
    + replace (nn0 - 2 + 1) with (nn0 - 1) by ring;
      assert (Hsub : sublist (nn0 - 1) nn0 l_out =
                     Znth (nn0 - 1) l_out 0 :: nil)
        by (replace (sublist (nn0 - 1) nn0 l_out)
              with (sublist (nn0 - 1) (nn0 - 1 + 1) l_out)
              by (f_equal; ring);
            apply sublist_single; rewrite PreH1; lia);
      replace (nn0 - (nn0 - 1)) with 1 by ring;
      change (UINT_MOD ^ 1) with UINT_MOD;
      rewrite Hsub; simpl; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_2_3 : mpn_div_qr_2_preinv_entail_wit_2_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_np (@nil Z) 0 (Znth (nn0 - 1) l_np 0) 0.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.undef_full_to_undef_seg qp0 (nn0 - 1)).
    replace (nn0 - 2 + 1) with (nn0 - 1) by ring.
    rewrite (UIntArray.seg_empty qp0 (nn0 - 1) (nn0 - 1)).
    cancel (UIntArray.full np0 nn0 l_np).
    cancel (UIntArray.undef_seg qp0 0 (nn0 - 1)).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
    cancel.
    Intros.
    repeat cancel.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; reflexivity.
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_nil; lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17); lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17);
      change UINT_MOD with 4294967296 in Hbound; lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17); lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17);
      change UINT_MOD with 4294967296 in Hbound;
      change UINT_MOD with 4294967296 in PreH8;
      change (4294967296 ÷ 2) with 2147483648 in PreH8;
      change UINT_MOD with 4294967296; lia.
    + replace (nn0 - 2 + 1) with (nn0 - 1) by ring;
      assert (Hsub : sublist (nn0 - 1) nn0 l_np =
                     Znth (nn0 - 1) l_np 0 :: nil)
        by (replace (sublist (nn0 - 1) nn0 l_np)
              with (sublist (nn0 - 1) (nn0 - 1 + 1) l_np)
              by (f_equal; ring);
            apply sublist_single; rewrite PreH16; lia);
      rewrite Hsub; simpl; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_2_4 : mpn_div_qr_2_preinv_entail_wit_2_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_np (@nil Z) 0 (Znth (nn0 - 1) l_np 0) 0.
  split_pure_spatial.
  -
    cancel (UIntArray.full np0 nn0 l_np).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_nil; lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17); lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17);
      change UINT_MOD with 4294967296 in Hbound; lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17); lia.
    + pose proof (list_within_bound_Znth_bound UINT_MOD l_np (nn0 - 1)) as Hbound;
      specialize (Hbound ltac:(rewrite PreH16; lia) PreH17);
      change UINT_MOD with 4294967296 in Hbound;
      change UINT_MOD with 4294967296 in PreH8;
      change (4294967296 ÷ 2) with 2147483648 in PreH8;
      change UINT_MOD with 4294967296; lia.
    + replace (nn0 - 2 + 1) with (nn0 - 1) by ring;
      assert (Hsub : sublist (nn0 - 1) nn0 l_np =
                     Znth (nn0 - 1) l_np 0 :: nil)
        by (replace (sublist (nn0 - 1) nn0 l_np)
              with (sublist (nn0 - 1) (nn0 - 1 + 1) l_np)
              by (f_equal; ring);
            apply sublist_single; rewrite PreH16; lia);
      rewrite Hsub; simpl; rewrite list_to_Z_cons; rewrite list_to_Z_nil; ring.
Qed.

Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_5_1 : mpn_div_qr_2_preinv_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_cur (qv :: l_done) (qv + qv_done * UINT_MOD) (rv1 * UINT_MOD + rv0) carry.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.seg_single qp0 i qv).
    replace (i - 1 + 1) with i by lia.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - 1) (qv :: nil) l_done).
    + dump_pre_spatial; lia.
    + simpl.
      rewrite PreH43.
      cancel (UIntArray.undef_seg qp0 0 i).
      cancel (UIntArray.seg qp0 i (nn0 - 1) (qv :: l_done)).
      cancel (UIntArray.full np0 nn0 l_np).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_cons; unfold Z.succ; rewrite PreH27; lia.
    + split.
      * split; [exact PreH1 | change UINT_MOD with 4294967296; change UINT_MAX with 4294967295 in PreH2; lia].
      * exact PreH29.
    + rewrite list_to_Z_cons; rewrite PreH30; ring.
    + apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact PreH3 | change UINT_MOD with 4294967296; lia] | exact PreH5].
    + replace (i - 1 + 1) with i by ring.
      rewrite (mpn_lshift_list_to_Z_suffix_cons UINT_MOD l_cur i nn0) by (try rewrite PreH26; lia).
      assert (Hpow : UINT_MOD ^ (nn0 - i) = UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))).
      { replace (nn0 - i) with (Z.succ (nn0 - (i + 1))) by lia.
        rewrite Z.pow_succ_r by lia.
        ring. }
      rewrite Hpow.
      replace (carry * (UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))) +
               (Znth i l_cur 0 + UINT_MOD * list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)))
        with (UINT_MOD * (carry * UINT_MOD ^ (nn0 - (i + 1)) +
                          list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)) +
              Znth i l_cur 0) by ring.
      rewrite PreH40.
      rewrite <- PreH31.
      replace (UINT_MOD * (qv_done * (d1_orig * UINT_MOD + d0_orig) + (r1 * UINT_MOD + r0)) +
               Znth i l_cur 0)
        with (qv_done * UINT_MOD * (d1_orig * UINT_MOD + d0_orig) +
              (r1 * UINT_MOD ^ 2 + r0 * UINT_MOD + Znth i l_cur 0)) by ring.
      rewrite PreH8.
      ring.
Qed.
Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_5_2 : mpn_div_qr_2_preinv_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_cur (qv :: l_done) (qv + qv_done * UINT_MOD) (rv1 * UINT_MOD + rv0) carry.
  split_pure_spatial.
  -
    sep_apply_l_atomic (UIntArray.seg_single qp0 i qv).
    replace (i - 1 + 1) with i by lia.
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg qp0 i (i + 1) (nn0 - 1) (qv :: nil) l_done).
    + dump_pre_spatial; lia.
    + simpl.
      cancel (UIntArray.undef_seg qp0 0 i).
      cancel (UIntArray.seg qp0 i (nn0 - 1) (qv :: l_done)).
      cancel (UIntArray.full np0 nn0 l_cur).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
      cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_cons; unfold Z.succ; rewrite PreH27; lia.
    + split.
      * split; [exact PreH1 | change UINT_MOD with 4294967296; change UINT_MAX with 4294967295 in PreH2; lia].
      * exact PreH29.
    + rewrite list_to_Z_cons; rewrite PreH30; ring.
    + apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact PreH3 | change UINT_MOD with 4294967296; lia] | exact PreH5].
    + replace (i - 1 + 1) with i by ring.
      rewrite (mpn_lshift_list_to_Z_suffix_cons UINT_MOD l_cur i nn0) by (try rewrite PreH26; lia).
      assert (Hpow : UINT_MOD ^ (nn0 - i) = UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))).
      { replace (nn0 - i) with (Z.succ (nn0 - (i + 1))) by lia.
        rewrite Z.pow_succ_r by lia.
        ring. }
      rewrite Hpow.
      replace (carry * (UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))) +
               (Znth i l_cur 0 + UINT_MOD * list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)))
        with (UINT_MOD * (carry * UINT_MOD ^ (nn0 - (i + 1)) +
                          list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)) +
              Znth i l_cur 0) by ring.
      rewrite PreH40.
      rewrite <- PreH31.
      replace (UINT_MOD * (qv_done * (d1_orig * UINT_MOD + d0_orig) + (r1 * UINT_MOD + r0)) +
               Znth i l_cur 0)
        with (qv_done * UINT_MOD * (d1_orig * UINT_MOD + d0_orig) +
              (r1 * UINT_MOD ^ 2 + r0 * UINT_MOD + Znth i l_cur 0)) by ring.
      rewrite PreH8.
      ring.
Qed.
Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_5_3 : mpn_div_qr_2_preinv_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_cur (qv :: l_done) (qv + qv_done * UINT_MOD) (rv1 * UINT_MOD + rv0) carry.
  split_pure_spatial.
  -
    rewrite PreH43.
    cancel (UIntArray.full np0 nn0 l_np).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_cons; unfold Z.succ; rewrite PreH27; lia.
    + split.
      * split; [exact PreH1 | change UINT_MOD with 4294967296; change UINT_MAX with 4294967295 in PreH2; lia].
      * exact PreH29.
    + rewrite list_to_Z_cons; rewrite PreH30; ring.
    + apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact PreH3 | change UINT_MOD with 4294967296; lia] | exact PreH5].
    + replace (i - 1 + 1) with i by ring.
      rewrite (mpn_lshift_list_to_Z_suffix_cons UINT_MOD l_cur i nn0) by (try rewrite PreH26; lia).
      assert (Hpow : UINT_MOD ^ (nn0 - i) = UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))).
      { replace (nn0 - i) with (Z.succ (nn0 - (i + 1))) by lia.
        rewrite Z.pow_succ_r by lia.
        ring. }
      rewrite Hpow.
      replace (carry * (UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))) +
               (Znth i l_cur 0 + UINT_MOD * list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)))
        with (UINT_MOD * (carry * UINT_MOD ^ (nn0 - (i + 1)) +
                          list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)) +
              Znth i l_cur 0) by ring.
      rewrite PreH40.
      rewrite <- PreH31.
      replace (UINT_MOD * (qv_done * (d1_orig * UINT_MOD + d0_orig) + (r1 * UINT_MOD + r0)) +
               Znth i l_cur 0)
        with (qv_done * UINT_MOD * (d1_orig * UINT_MOD + d0_orig) +
              (r1 * UINT_MOD ^ 2 + r0 * UINT_MOD + Znth i l_cur 0)) by ring.
      rewrite PreH8.
      ring.
Qed.
Lemma proof_of_mpn_div_qr_2_preinv_entail_wit_5_4 : mpn_div_qr_2_preinv_entail_wit_5_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_cur (qv :: l_done) (qv + qv_done * UINT_MOD) (rv1 * UINT_MOD + rv0) carry.
  split_pure_spatial.
  -
    cancel (UIntArray.full np0 nn0 l_cur).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"shift") # UInt |-> shift_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d1") # UInt |-> d1_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"d0") # UInt |-> d0_orig).
    cancel (&(inv0 # "gmp_div_inverse" ->ₛ"di") # UInt |-> di_orig).
  -
    split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + rewrite Zlength_cons; unfold Z.succ; rewrite PreH27; lia.
    + split.
      * split; [exact PreH1 | change UINT_MOD with 4294967296; change UINT_MAX with 4294967295 in PreH2; lia].
      * exact PreH29.
    + rewrite list_to_Z_cons; rewrite PreH30; ring.
    + apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [exact PreH3 | change UINT_MOD with 4294967296; lia] | exact PreH5].
    + replace (i - 1 + 1) with i by ring.
      rewrite (mpn_lshift_list_to_Z_suffix_cons UINT_MOD l_cur i nn0) by (try rewrite PreH26; lia).
      assert (Hpow : UINT_MOD ^ (nn0 - i) = UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))).
      { replace (nn0 - i) with (Z.succ (nn0 - (i + 1))) by lia.
        rewrite Z.pow_succ_r by lia.
        ring. }
      rewrite Hpow.
      replace (carry * (UINT_MOD * UINT_MOD ^ (nn0 - (i + 1))) +
               (Znth i l_cur 0 + UINT_MOD * list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)))
        with (UINT_MOD * (carry * UINT_MOD ^ (nn0 - (i + 1)) +
                          list_to_Z UINT_MOD (sublist (i + 1) nn0 l_cur)) +
              Znth i l_cur 0) by ring.
      rewrite PreH40.
      rewrite <- PreH31.
      replace (UINT_MOD * (qv_done * (d1_orig * UINT_MOD + d0_orig) + (r1 * UINT_MOD + r0)) +
               Znth i l_cur 0)
        with (qv_done * UINT_MOD * (d1_orig * UINT_MOD + d0_orig) +
              (r1 * UINT_MOD ^ 2 + r0 * UINT_MOD + Znth i l_cur 0)) by ring.
      rewrite PreH8.
      ring.
Qed.
