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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_udiv_qrnnd_preinv_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import gmp_udiv_qrnnd_preinv_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_1 : gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hql: unsigned_last_nbits (w0_value + nl) 32 = w0_value + nl) by
    (unfold unsigned_last_nbits in PreH3 |- *;
     change (2 ^ 32) with 4294967296 in *;
     assert (Hcond: (nl + w0_value) mod 4294967296 >= w0_value) by
       (replace (nl + w0_value) with (w0_value + nl) by ring;
        exact PreH3);
     pose proof (Z_mod_add_uncarry nl w0_value 4294967296
       ltac:(lia) ltac:(lia) ltac:(lia) Hcond) as Hunc;
     replace (w0_value + nl) with (nl + w0_value) by ring;
     symmetry; exact Hunc).
  assert (Hqh: unsigned_last_nbits (w1_value + (nh + 1)) 32 =
               w1_value + (nh + 1)) by
    (apply unsigned_last_nbits_eq; change (2 ^ 32) with 4294967296;
     change UINT_MOD with 4294967296 in *;
     change (4294967296 ÷ 2) with 2147483648 in *; nia).
  rewrite Hqh; repeat rewrite unsigned_revolutive by lia.
  replace (Z.land (-0) d) with 0 by reflexivity.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  rewrite Hqh in *.
  repeat rewrite unsigned_revolutive in * by lia.
  rewrite Hql in PreH2.
  replace (w1_value + (nh + 1) + 0) with
    (w1_value + (nh + 1)) in PreH2 by ring.
  rewrite Hqh in PreH2.
  repeat rewrite unsigned_revolutive in PreH2 by lia.
  replace (Z.land (-0) d) with 0 in PreH1 by reflexivity.
  repeat rewrite Z.add_0_r in PreH1; repeat rewrite Z.add_0_l in PreH1.
  repeat rewrite unsigned_revolutive in PreH1 by lia.
  rewrite Hqh in PreH1.
  repeat rewrite unsigned_revolutive in PreH1 by lia.
  rewrite unsigned_last_nbits_sub_low_32.
  change UINT_MOD with 4294967296 in *.
  replace (nl - (w1_value + (nh + 1)) * d) with
    ((nh * 4294967296 + nl -
      (w1_value + nh + 1 + 0) * d) +
     (- nh) * 4294967296) by ring.
  rewrite unsigned_last_nbits_add_mul_32.
  set (R := nh * 4294967296 + nl -
            (w1_value + nh + 1 + 0) * d) in *.
  rewrite unsigned_last_nbits_sub_low_32 in PreH1, PreH2.
  replace (nl - (w1_value + (nh + 1)) * d) with
    (R + (- nh) * 4294967296) in PreH1 by (subst R; ring).
  replace (nl - (w1_value + (nh + 1)) * d) with
    (R + (- nh) * 4294967296) in PreH2 by (subst R; ring).
  rewrite unsigned_last_nbits_add_mul_32 in PreH1, PreH2.
  assert (Hql_range: 0 <= w0_value + nl < 4294967296) by
    (pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
       ltac:(lia)) as Hr;
     rewrite Hql in Hr; lia).
  assert (Hdlo: 2147483648 <= d) by
    (change (4294967296 ÷ 2) with 2147483648 in PreH21; lia).
  assert (Hc0: 0 = 0 \/ 0 = 1) by (left; reflexivity).
  assert (Hcarry0: w0_value + nl =
                    0 * 4294967296 + (w0_value + nl)) by ring.
  pose proof (udiv_preinv_error_range d di nh nl
    w0_value w1_value (w0_value + nl) 0 Hdlo PreH22 PreH23 PreH24
    PreH17 PreH18 PreH19 PreH20 PreH7 PreH8 PreH4 PreH10
    (proj1 Hql_range) (proj2 Hql_range) Hc0 Hcarry0 PreH16 PreH25 PreH26)
    as HRrange.
  fold R in HRrange.
  destruct (Z_lt_ge_dec R 0) as [HRneg | HRnonneg].
  - assert (HuR: unsigned_last_nbits R 32 = R + 4294967296).
    { unfold unsigned_last_nbits.
      change (2 ^ 32) with 4294967296.
      symmetry.
      apply Z.mod_unique with (q := -1); [left; lia | ring]. }
    rewrite HuR in PreH2.
    set (e := 4294967296 ^ 2 - (di + 4294967296) * d).
    pose proof (udiv_preinv_e_bounds d di Hdlo PreH22 PreH23 PreH24
      PreH25 PreH26) as He.
    fold e in He.
    assert (Hdi_eq: di * d =
      4294967296 ^ 2 - 4294967296 * d - e) by (subst e; ring).
    assert (Hmul_d:
      (w1_value * 4294967296 + w0_value) * d =
      nh * di * d) by (rewrite PreH16; ring).
    assert (Hformula:
      4294967296 * R =
      w0_value * d + nl * 4294967296 + nh * e -
      d * 4294967296) by (subst R; nia).
    assert (Hgt: R + 4294967296 > w0_value + nl).
    { enough (0 < 4294967296 * (R + 4294967296 -
                 (w0_value + nl))) by nia.
      replace (4294967296 * (R + 4294967296 - (w0_value + nl))) with
        (4294967296 * R +
         4294967296 * (4294967296 - (w0_value + nl))) by ring.
      rewrite Hformula.
      replace (nl * 4294967296 +
               4294967296 * (4294967296 - (w0_value + nl))) with
        (4294967296 * (4294967296 - w0_value)) by ring.
      nia. }
    lia.
  - assert (HuR: unsigned_last_nbits R 32 = R).
    { apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296. lia. }
    rewrite HuR in PreH1.
    rewrite HuR.
    assert (Hqplus_range: 0 <= w1_value + (nh + 1) + 1 < 4294967296).
    { split; [lia|].
      assert (HNlt: nh * 4294967296 + nl < d * 4294967296)
        by nia.
      assert (HRge: R >= d) by lia.
      subst R. nia. }
    rewrite unsigned_last_nbits_eq by
      (change (2 ^ 32) with 4294967296; exact Hqplus_range).
    subst R. ring.
Qed.
Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_2 : gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Z.land (-0) d) with 0 by reflexivity.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (nl -
        unsigned_last_nbits
          (unsigned_last_nbits
             (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 *
           d) 32) 32) 32 ltac:(lia)) as Hr.
  change (2 ^ 32) with 4294967296 in Hr.
  change UINT_MOD with 4294967296 in *.
  change (4294967296 ÷ 2) with 2147483648 in *.
  replace (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) with
    (unsigned_last_nbits (w1_value + (nh + 1)) 32) in Hr by ring.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_3 : gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    ((unsigned_last_nbits
        (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 + -0) + 1)
    32 ltac:(lia)) as Hq.
  change UINT_MAX with 4294967295.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_4 : gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    ((unsigned_last_nbits
        (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 + -0) + 1)
    32 ltac:(lia)) as Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_1 : gmp_udiv_qrnnd_preinv_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_1.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_2.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_3.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_1_split_goal_4.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_1 : gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hql: unsigned_last_nbits (w0_value + nl) 32 = w0_value + nl) by
    (unfold unsigned_last_nbits in PreH3 |- *;
     change (2 ^ 32) with 4294967296 in *;
     assert (Hcond: (nl + w0_value) mod 4294967296 >= w0_value) by
       (replace (nl + w0_value) with (w0_value + nl) by ring;
        exact PreH3);
     pose proof (Z_mod_add_uncarry nl w0_value 4294967296
       ltac:(lia) ltac:(lia) ltac:(lia) Hcond) as Hunc;
     replace (w0_value + nl) with (nl + w0_value) by ring;
     symmetry; exact Hunc).
  assert (Hqh: unsigned_last_nbits (w1_value + (nh + 1)) 32 =
               w1_value + (nh + 1)) by
    (apply unsigned_last_nbits_eq; change (2 ^ 32) with 4294967296;
     change UINT_MOD with 4294967296 in *;
     change (4294967296 ÷ 2) with 2147483648 in *; nia).
  assert (Hm1: unsigned_last_nbits (-1) 32 = 4294967295) by reflexivity.
  rewrite Hqh; rewrite Hm1.
  repeat rewrite unsigned_revolutive by lia.
  rewrite Z_land_m1_l.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  rewrite Hqh in *.
  repeat rewrite unsigned_revolutive in * by lia.
  rewrite Hql in PreH2.
  replace (w1_value + (nh + 1) + 0) with
    (w1_value + (nh + 1)) in PreH2 by ring.
  rewrite Hqh in PreH2.
  repeat rewrite unsigned_revolutive in PreH2 by lia.
  rewrite unsigned_last_nbits_sub_low_32.
  change UINT_MOD with 4294967296 in *.
  replace (nl - (w1_value + (nh + 1)) * d) with
    ((nh * 4294967296 + nl -
      (w1_value + nh + 1 + 0) * d) +
     (- nh) * 4294967296) by ring.
  rewrite unsigned_last_nbits_add_mul_32.
  set (R := nh * 4294967296 + nl -
            (w1_value + nh + 1 + 0) * d) in *.
  rewrite unsigned_last_nbits_sub_low_32 in PreH2.
  replace (nl - (w1_value + (nh + 1)) * d) with
    (R + (- nh) * 4294967296) in PreH2 by (subst R; ring).
  rewrite unsigned_last_nbits_add_mul_32 in PreH2.
  replace (w1_value + (nh + 1) + 0) with
    (w1_value + (nh + 1)) in PreH1 by ring.
  rewrite Hqh in PreH1.
  repeat rewrite unsigned_revolutive in PreH1 by lia.
  rewrite Z_land_m1_l in PreH1.
  replace (nl - (w1_value + (nh + 1)) * d) with
    (R + (- nh) * 4294967296) in PreH1 by (subst R; ring).
  replace (unsigned_last_nbits (R + (- nh) * 4294967296) 32) with
    (unsigned_last_nbits R 32) in PreH1 by
      (rewrite unsigned_last_nbits_add_mul_32; reflexivity).
  assert (Hql_range: 0 <= w0_value + nl < 4294967296) by
    (pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
       ltac:(lia)) as Hr;
     rewrite Hql in Hr; lia).
  assert (Hdlo: 2147483648 <= d) by
    (change (4294967296 ÷ 2) with 2147483648 in PreH21; lia).
  assert (Hc0: 0 = 0 \/ 0 = 1) by (left; reflexivity).
  assert (Hcarry0: w0_value + nl =
                    0 * 4294967296 + (w0_value + nl)) by ring.
  pose proof (udiv_preinv_error_range d di nh nl
    w0_value w1_value (w0_value + nl) 0 Hdlo PreH22 PreH23 PreH24
    PreH17 PreH18 PreH19 PreH20 PreH7 PreH8 PreH4 PreH10
    (proj1 Hql_range) (proj2 Hql_range) Hc0 Hcarry0 PreH16 PreH25 PreH26)
    as HRrange.
  fold R in HRrange.
  set (e := 4294967296 ^ 2 - (di + 4294967296) * d).
  pose proof (udiv_preinv_e_bounds d di Hdlo PreH22 PreH23 PreH24
    PreH25 PreH26) as He.
  fold e in He.
  assert (Hformula:
    4294967296 * R =
    w0_value * d + nl * 4294967296 + nh * e -
    d * 4294967296) by (subst R e; nia).
  assert (HR_nonneg_le: R >= 0 -> R <= w0_value + nl).
  { intro HRn.
    enough (4294967296 * R <= 4294967296 * (w0_value + nl)) by nia.
    rewrite Hformula.
    replace (4294967296 * (w0_value + nl)) with
      (w0_value * 4294967296 + nl * 4294967296) by ring.
    nia. }
  assert (HRneg: R < 0).
  { destruct (Z_lt_ge_dec R 0) as [Hlt | Hge]; [exact Hlt|].
    pose proof (HR_nonneg_le Hge).
    assert (HuR_nonneg: unsigned_last_nbits R 32 = R).
    { apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296. lia. }
    rewrite HuR_nonneg in PreH2.
    lia. }
  assert (HuR: unsigned_last_nbits R 32 = R + 4294967296).
  { unfold unsigned_last_nbits.
    change (2 ^ 32) with 4294967296.
    symmetry.
    apply Z.mod_unique with (q := -1); [left; lia | ring]. }
  rewrite HuR.
  assert (HRd_range: 0 <= R + d < 4294967296).
  { split.
    - enough (0 <= 4294967296 * (R + d)) by nia.
      replace (4294967296 * (R + d)) with
        (4294967296 * R + 4294967296 * d) by ring.
      rewrite Hformula. nia.
    - lia. }
  replace (unsigned_last_nbits (R + 4294967296 + d) 32) with
    (R + d).
  2:{ replace (R + 4294967296 + d) with
        ((R + d) + 1 * 4294967296) by ring.
      rewrite unsigned_last_nbits_add_mul_32.
      symmetry.
      apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      exact HRd_range. }
  subst R.
  replace (unsigned_last_nbits
    (unsigned_last_nbits (w1_value + (nh + 1) + 4294967295) 32 + 1) 32)
    with (w1_value + nh + 1).
  - ring.
  - assert (Hqrange0: 0 <= w1_value + (nh + 1) < 4294967296).
    { pose proof (unsigned_Lastnbits_range (w1_value + (nh + 1)) 32
        ltac:(lia)) as Hr.
      rewrite Hqh in Hr.
      change UINT_MOD with 4294967296 in *.
      lia. }
    replace (w1_value + (nh + 1) + 4294967295) with
      ((w1_value + nh) + 1 * 4294967296) by ring.
    rewrite unsigned_last_nbits_add_mul_32.
    replace (unsigned_last_nbits (w1_value + nh) 32) with
      (w1_value + nh).
    + symmetry.
      apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      lia.
    + symmetry.
      apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      lia.
Qed.
Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_2 : gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Z_land_m1_l.
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (nl -
        unsigned_last_nbits
          (unsigned_last_nbits
             (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 *
           d) 32) 32 + d) 32 ltac:(lia)) as Hr.
  change (2 ^ 32) with 4294967296 in Hr.
  change UINT_MOD with 4294967296 in *.
  change (4294967296 ÷ 2) with 2147483648 in *.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_3 : gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (unsigned_last_nbits
          (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 +
        unsigned_last_nbits (-1) 32) 32 + 1) 32 ltac:(lia)) as Hq.
  change UINT_MAX with 4294967295.
  change (2 ^ 32) with 4294967296 in Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_4 : gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (unsigned_last_nbits
          (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 0) 32 +
        unsigned_last_nbits (-1) 32) 32 + 1) 32 ltac:(lia)) as Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_2 : gmp_udiv_qrnnd_preinv_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_1.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_2.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_3.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_2_split_goal_4.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_1 : gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hql: unsigned_last_nbits (w0_value + nl) 32 =
               w0_value + nl - 4294967296) by
    (unfold unsigned_last_nbits in PreH3 |- *;
     change (2 ^ 32) with 4294967296 in *;
     assert (Hcond: (nl + w0_value) mod 4294967296 < w0_value) by
       (replace (nl + w0_value) with (w0_value + nl) by ring;
        exact PreH3);
     pose proof (Z_mod_add_carry nl w0_value 4294967296
       ltac:(lia) ltac:(lia) ltac:(lia) Hcond) as Hcarry;
     replace (w0_value + nl) with (nl + w0_value) by ring;
     lia).
  assert (Hqh: unsigned_last_nbits (w1_value + (nh + 1)) 32 =
               w1_value + (nh + 1)) by
    (apply unsigned_last_nbits_eq; change (2 ^ 32) with 4294967296;
     change UINT_MOD with 4294967296 in *;
     change (4294967296 ÷ 2) with 2147483648 in *; nia).
  rewrite Hqh; repeat rewrite unsigned_revolutive by lia.
  replace (Z.land (-0) d) with 0 by reflexivity.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  rewrite Hqh in *.
  repeat rewrite unsigned_revolutive in * by lia.
  rewrite Hql in PreH2.
  replace (w1_value + (nh + 1) + 1) with
    (w1_value + (nh + 2)) in PreH2 by ring.
  assert (Hqbase_range: 0 <= w1_value + (nh + 1) < 4294967296).
  { pose proof (unsigned_Lastnbits_range (w1_value + (nh + 1)) 32
      ltac:(lia)) as Hr.
    rewrite Hqh in Hr.
    change (2 ^ 32) with 4294967296 in Hr.
    change UINT_MOD with 4294967296 in *.
    lia. }
  assert (Hq0_range: 0 <= w1_value + (nh + 2) < 4294967296).
  { split; [lia|].
    destruct (Z_lt_ge_dec (w1_value + (nh + 2)) 4294967296)
      as [Hlt | Hge]; [lia|].
    assert (Hq0eq: w1_value + (nh + 2) = 4294967296) by lia.
    replace (unsigned_last_nbits (w1_value + (nh + 2)) 32) with
      0 in PreH2.
    2:{ rewrite Hq0eq.
        unfold unsigned_last_nbits.
        change (2 ^ 32) with 4294967296.
        rewrite Z.mod_same by lia.
        reflexivity. }
    replace (unsigned_last_nbits (0 * d) 32) with 0 in PreH2
      by reflexivity.
    replace (unsigned_last_nbits (nl - 0) 32) with nl in PreH2.
    2:{ replace (nl - 0) with nl by ring.
        symmetry.
        apply unsigned_last_nbits_eq.
        change (2 ^ 32) with 4294967296.
        change UINT_MOD with 4294967296 in *.
        lia. }
    change UINT_MOD with 4294967296 in *.
    lia. }
  replace (unsigned_last_nbits (w1_value + (nh + 2)) 32) with
    (w1_value + (nh + 2)) in PreH2 by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; exact Hq0_range).
  replace (w1_value + (nh + 2)) with
    (w1_value + (nh + 1) + 1) in PreH2 by ring.
  replace (unsigned_last_nbits (w1_value + (nh + 1) + 1) 32)
    with (w1_value + (nh + 1) + 1) in PreH1 by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; lia).
  replace (Z.land (-0) d) with 0 in PreH1 by reflexivity.
  repeat rewrite Z.add_0_r in PreH1; repeat rewrite Z.add_0_l in PreH1.
  change UINT_MOD with 4294967296 in *.
  replace (unsigned_last_nbits (w1_value + (nh + 1) + 1) 32)
    with (w1_value + (nh + 1) + 1) by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; lia).
  rewrite unsigned_last_nbits_sub_low_32.
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    ((nh * 4294967296 + nl -
      (w1_value + nh + 1 + 1) * d) +
     (- nh) * 4294967296) by ring.
  rewrite unsigned_last_nbits_add_mul_32.
  set (R := nh * 4294967296 + nl -
            (w1_value + nh + 1 + 1) * d) in *.
  rewrite unsigned_last_nbits_sub_low_32 in PreH1, PreH2.
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    (R + (- nh) * 4294967296) in PreH1 by (subst R; ring).
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    (R + (- nh) * 4294967296) in PreH2 by (subst R; ring).
  rewrite unsigned_last_nbits_add_mul_32 in PreH1, PreH2.
  assert (Hql_range: 0 <= w0_value + nl - 4294967296 < 4294967296) by
    (pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
       ltac:(lia)) as Hr;
     rewrite Hql in Hr; change (2 ^ 32) with 4294967296 in Hr; lia).
  assert (Hdlo: 2147483648 <= d) by
    (change (4294967296 ÷ 2) with 2147483648 in PreH21; lia).
  assert (Hc1: 1 = 0 \/ 1 = 1) by (right; reflexivity).
  assert (Hcarry1: w0_value + nl =
                    1 * 4294967296 + (w0_value + nl - 4294967296))
    by ring.
  pose proof (udiv_preinv_error_range d di nh nl
    w0_value w1_value (w0_value + nl - 4294967296) 1
    Hdlo PreH22 PreH23 PreH24 PreH17 PreH18 PreH19 PreH20
    PreH7 PreH8 PreH4 PreH10 (proj1 Hql_range) (proj2 Hql_range)
    Hc1 Hcarry1 PreH16 PreH25 PreH26) as HRrange.
  fold R in HRrange.
  destruct (Z_lt_ge_dec R 0) as [HRneg | HRnonneg].
  - assert (HuR: unsigned_last_nbits R 32 = R + 4294967296).
    { unfold unsigned_last_nbits.
      change (2 ^ 32) with 4294967296.
      symmetry.
      apply Z.mod_unique with (q := -1); [left; lia | ring]. }
    rewrite HuR in PreH2.
    set (e := 4294967296 ^ 2 - (di + 4294967296) * d).
    pose proof (udiv_preinv_e_bounds d di Hdlo PreH22 PreH23
      PreH24 PreH25 PreH26) as He.
    fold e in He.
    assert (Hformula:
      4294967296 * R =
      w0_value * d + nl * 4294967296 + nh * e -
      2 * d * 4294967296) by (subst R e; nia).
    assert (Hgt: R + 4294967296 > w0_value + nl - 4294967296).
    { enough (0 < 4294967296 *
                 (R + 4294967296 - (w0_value + nl - 4294967296)))
        by nia.
      replace (4294967296 *
                 (R + 4294967296 - (w0_value + nl - 4294967296))) with
        (4294967296 * R +
         4294967296 * (2 * 4294967296 - w0_value - nl)) by ring.
      rewrite Hformula. nia. }
    lia.
  - assert (HuR: unsigned_last_nbits R 32 = R).
    { apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296. lia. }
    rewrite HuR in PreH1.
    rewrite HuR in PreH1.
    rewrite HuR.
    assert (Hqplus_range:
      0 <= w1_value + (nh + 1) + 1 + 1 < 4294967296).
    { split; [lia|].
      assert (HNlt: nh * 4294967296 + nl <
                     d * 4294967296) by nia.
      assert (HRge: R >= d) by lia.
      subst R.
      apply (Zmult_lt_reg_r
        (w1_value + (nh + 1) + 1 + 1) 4294967296 d).
      + lia.
      + assert (Hleprod:
          (w1_value + (nh + 1) + 1 + 1) * d <=
          nh * 4294967296 + nl) by lia.
        assert (Hltprod:
          nh * 4294967296 + nl < 4294967296 * d) by lia.
        lia. }
    rewrite unsigned_last_nbits_eq by
      (change (2 ^ 32) with 4294967296; exact Hqplus_range).
    subst R. ring.
Qed.
Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_2 : gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Z.land (-0) d) with 0 by reflexivity.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (nl -
        unsigned_last_nbits
          (unsigned_last_nbits
             (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 1) 32 *
           d) 32) 32) 32 ltac:(lia)) as Hr.
  change (2 ^ 32) with 4294967296 in Hr.
  change UINT_MOD with 4294967296 in *.
  change (4294967296 ÷ 2) with 2147483648 in *.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_3 : gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (((unsigned_last_nbits
         (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 1) 32 + -0)
      + 1)) 32 ltac:(lia)) as Hq.
  change UINT_MAX with 4294967295.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_4 : gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (unsigned_Lastnbits_range
    (((unsigned_last_nbits
         (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 1) 32 + -0)
      + 1)) 32 ltac:(lia)) as Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_3 : gmp_udiv_qrnnd_preinv_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_1.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_2.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_3.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_3_split_goal_4.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_1 : gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hql: unsigned_last_nbits (w0_value + nl) 32 =
               w0_value + nl - 4294967296) by
    (unfold unsigned_last_nbits in PreH3 |- *;
     change (2 ^ 32) with 4294967296 in *;
     assert (Hcond: (nl + w0_value) mod 4294967296 < w0_value) by
       (replace (nl + w0_value) with (w0_value + nl) by ring;
        exact PreH3);
     pose proof (Z_mod_add_carry nl w0_value 4294967296
       ltac:(lia) ltac:(lia) ltac:(lia) Hcond) as Hcarry;
     replace (w0_value + nl) with (nl + w0_value) by ring;
     lia).
  assert (Hqh: unsigned_last_nbits (w1_value + (nh + 1)) 32 =
               w1_value + (nh + 1)) by
    (apply unsigned_last_nbits_eq; change (2 ^ 32) with 4294967296;
     change UINT_MOD with 4294967296 in *;
     change (4294967296 ÷ 2) with 2147483648 in *; nia).
  assert (Hm1: unsigned_last_nbits (-1) 32 = 4294967295) by reflexivity.
  rewrite Hqh; rewrite Hm1.
  repeat rewrite unsigned_revolutive by lia.
  rewrite Z_land_m1_l.
  repeat rewrite Z.add_0_r; repeat rewrite Z.add_0_l.
  rewrite Hqh in *.
  repeat rewrite unsigned_revolutive in * by lia.
  rewrite Hql in PreH2.
  replace (w1_value + (nh + 1) + 1) with
    (w1_value + (nh + 2)) in PreH2 by ring.
  assert (Hqbase_range: 0 <= w1_value + (nh + 1) < 4294967296).
  { pose proof (unsigned_Lastnbits_range (w1_value + (nh + 1)) 32
      ltac:(lia)) as Hr.
    rewrite Hqh in Hr.
    change (2 ^ 32) with 4294967296 in Hr.
    change UINT_MOD with 4294967296 in *.
    lia. }
  assert (Hq0_range: 0 <= w1_value + (nh + 2) < 4294967296).
  { split; [lia|].
    destruct (Z_lt_ge_dec (w1_value + (nh + 2)) 4294967296)
      as [Hlt | Hge]; [lia|].
    assert (Hq0eq: w1_value + (nh + 2) = 4294967296) by lia.
    replace (unsigned_last_nbits (w1_value + (nh + 2)) 32) with
      0 in PreH2.
    2:{ rewrite Hq0eq.
        unfold unsigned_last_nbits.
        change (2 ^ 32) with 4294967296.
        rewrite Z.mod_same by lia.
        reflexivity. }
    replace (unsigned_last_nbits (0 * d) 32) with 0 in PreH2
      by reflexivity.
    replace (unsigned_last_nbits (nl - 0) 32) with nl in PreH2.
    2:{ replace (nl - 0) with nl by ring.
        symmetry.
        apply unsigned_last_nbits_eq.
        change (2 ^ 32) with 4294967296.
        change UINT_MOD with 4294967296 in *.
        lia. }
    change UINT_MOD with 4294967296 in *.
    assert (Hq0_w0_le_d: w0_value <= d).
    { set (e := 4294967296 ^ 2 - (di + 4294967296) * d).
      pose proof (udiv_preinv_e_bounds d di
        ltac:(change (4294967296 ÷ 2) with 2147483648 in PreH21; lia)
        PreH22 PreH23 PreH24 PreH25 PreH26) as He.
      fold e in He.
      subst e.
      nia. }
    assert (Hcarry_low: 4294967296 <= w0_value + nl).
    { pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
        ltac:(lia)) as Hr.
      rewrite Hql in Hr.
      change (2 ^ 32) with 4294967296 in Hr.
      lia. }
    assert (Hpre1_simpl: unsigned_last_nbits (nl + d) 32 >= d).
    { replace (w1_value + (nh + 1) + 1) with 4294967296 in PreH1
        by lia.
      replace (unsigned_last_nbits 4294967296 32) with 0 in PreH1.
      2:{ unfold unsigned_last_nbits.
          change (2 ^ 32) with 4294967296.
          rewrite Z.mod_same by lia.
          reflexivity. }
      replace (unsigned_last_nbits (0 * d) 32) with 0 in PreH1
        by reflexivity.
      replace (nl - 0) with nl in PreH1 by ring.
      replace (unsigned_last_nbits nl 32) with nl in PreH1.
      2:{ symmetry.
          apply unsigned_last_nbits_eq.
          change (2 ^ 32) with 4294967296.
          lia. }
      rewrite Z_land_m1_l in PreH1.
      exact PreH1. }
    assert (Hnl_d_lt: nl + d < 4294967296).
    { destruct (Z_lt_ge_dec (nl + d) 4294967296) as [Hlt | Hge2];
        [lia|].
      assert (Hsum_hi: nl + d < 2 * 4294967296) by lia.
      replace (unsigned_last_nbits (nl + d) 32) with
        (nl + d - 4294967296) in Hpre1_simpl.
      - lia.
      - unfold unsigned_last_nbits.
        change (2 ^ 32) with 4294967296.
        rewrite Z.mod_eq by lia.
        assert (Hdiv1: 1 = (nl + d) / 4294967296).
        { apply Z.div_unique with (r := nl + d - 4294967296);
            lia. }
        rewrite <- Hdiv1.
        ring. }
    lia. }
  replace (unsigned_last_nbits (w1_value + (nh + 2)) 32) with
    (w1_value + (nh + 2)) in PreH2 by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; exact Hq0_range).
  replace (w1_value + (nh + 2)) with
    (w1_value + (nh + 1) + 1) in PreH2 by ring.
  replace (unsigned_last_nbits (w1_value + (nh + 1) + 1) 32)
    with (w1_value + (nh + 1) + 1) by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; lia).
  rewrite unsigned_last_nbits_sub_low_32.
  change UINT_MOD with 4294967296 in *.
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    ((nh * 4294967296 + nl -
      (w1_value + nh + 1 + 1) * d) +
     (- nh) * 4294967296) by ring.
  rewrite unsigned_last_nbits_add_mul_32.
  set (R := nh * 4294967296 + nl -
            (w1_value + nh + 1 + 1) * d) in *.
  replace (unsigned_last_nbits (w1_value + (nh + 1) + 1) 32)
    with (w1_value + (nh + 1) + 1) in PreH1 by
    (symmetry; apply unsigned_last_nbits_eq;
     change (2 ^ 32) with 4294967296; lia).
  rewrite unsigned_last_nbits_sub_low_32 in PreH1, PreH2.
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    (R + (- nh) * 4294967296) in PreH1 by (subst R; ring).
  replace (nl - (w1_value + (nh + 1) + 1) * d) with
    (R + (- nh) * 4294967296) in PreH2 by (subst R; ring).
  rewrite unsigned_last_nbits_add_mul_32 in PreH1, PreH2.
  rewrite Z_land_m1_l in PreH1.
  assert (Hql_range: 0 <= w0_value + nl - 4294967296 < 4294967296) by
    (pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
       ltac:(lia)) as Hr;
     rewrite Hql in Hr; change (2 ^ 32) with 4294967296 in Hr; lia).
  assert (Hdlo: 2147483648 <= d) by
    (change (4294967296 ÷ 2) with 2147483648 in PreH21; lia).
  assert (Hc1: 1 = 0 \/ 1 = 1) by (right; reflexivity).
  assert (Hcarry1: w0_value + nl =
                    1 * 4294967296 + (w0_value + nl - 4294967296))
    by ring.
  pose proof (udiv_preinv_error_range d di nh nl
    w0_value w1_value (w0_value + nl - 4294967296) 1
    Hdlo PreH22 PreH23 PreH24 PreH17 PreH18 PreH19 PreH20
    PreH7 PreH8 PreH4 PreH10 (proj1 Hql_range) (proj2 Hql_range)
    Hc1 Hcarry1 PreH16 PreH25 PreH26) as HRrange.
  fold R in HRrange.
  set (e := 4294967296 ^ 2 - (di + 4294967296) * d).
  pose proof (udiv_preinv_e_bounds d di Hdlo PreH22 PreH23
    PreH24 PreH25 PreH26) as He.
  fold e in He.
  assert (Hformula:
    4294967296 * R =
    w0_value * d + nl * 4294967296 + nh * e -
    2 * d * 4294967296) by (subst R e; nia).
  assert (Hcarry_low: 4294967296 <= w0_value + nl).
  { pose proof (unsigned_Lastnbits_range (w0_value + nl) 32
      ltac:(lia)) as Hr.
    rewrite Hql in Hr.
    change (2 ^ 32) with 4294967296 in Hr.
    lia. }
  assert (Hbase_nonneg:
    0 <= w0_value * d + nl * 4294967296 - d * 4294967296).
  { replace (w0_value * d + nl * 4294967296 -
             d * 4294967296) with
      ((nl - (4294967296 - w0_value)) * 4294967296 +
       (4294967296 - w0_value) * (4294967296 - d)) by ring.
    apply Z.add_nonneg_nonneg; apply Z.mul_nonneg_nonneg; lia. }
  assert (HRd_nonneg: 0 <= R + d).
  { enough (0 <= 4294967296 * (R + d)) by nia.
    replace (4294967296 * (R + d)) with
      (4294967296 * R + 4294967296 * d) by ring.
    rewrite Hformula.
    nia. }
  assert (HRnonneg: R >= 0).
  { destruct (Z_lt_ge_dec R 0) as [HRlt | HRge]; [|lia].
    assert (HuR_neg: unsigned_last_nbits R 32 = R + 4294967296).
    { unfold unsigned_last_nbits.
      change (2 ^ 32) with 4294967296.
      symmetry.
      apply Z.mod_unique with (q := -1); [left; lia | ring]. }
    rewrite HuR_neg in PreH1.
    replace (unsigned_last_nbits (R + 4294967296 + d) 32) with
      (R + d) in PreH1.
    2:{ replace (R + 4294967296 + d) with
          ((R + d) + 1 * 4294967296) by ring.
        rewrite unsigned_last_nbits_add_mul_32.
        symmetry.
        apply unsigned_last_nbits_eq.
        change (2 ^ 32) with 4294967296.
        lia. }
    lia. }
  assert (HRd_range: 0 <= R + d < 4294967296).
  { split; [exact HRd_nonneg|].
    destruct (Z_lt_ge_dec (R + d) 4294967296) as [Hlt | Hge_sum];
      [lia|].
    assert (HuR_nonneg: unsigned_last_nbits R 32 = R).
    { apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      lia. }
    rewrite HuR_nonneg in PreH1.
    replace (unsigned_last_nbits (R + d) 32) with
      (R + d - 4294967296) in PreH1.
    - lia.
    - unfold unsigned_last_nbits.
      change (2 ^ 32) with 4294967296.
      rewrite Z.mod_eq by lia.
      assert (Hdiv1: 1 = (R + d) / 4294967296).
      { apply Z.div_unique with (r := R + d - 4294967296); lia. }
      rewrite <- Hdiv1.
      ring. }
  assert (HuR: unsigned_last_nbits R 32 = R).
  { apply unsigned_last_nbits_eq.
    change (2 ^ 32) with 4294967296.
    lia. }
  rewrite HuR.
  replace (unsigned_last_nbits (R + d) 32) with (R + d).
  2:{ symmetry.
      apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      exact HRd_range. }
  replace (unsigned_last_nbits
    (unsigned_last_nbits (w1_value + (nh + 1) + 1 + 4294967295) 32 + 1) 32)
    with (w1_value + (nh + 1) + 1).
  2:{ replace (w1_value + (nh + 1) + 1 + 4294967295) with
        ((w1_value + (nh + 1)) + 1 * 4294967296) by ring.
      rewrite unsigned_last_nbits_add_mul_32.
      rewrite Hqh.
      symmetry.
      apply unsigned_last_nbits_eq.
      change (2 ^ 32) with 4294967296.
      lia. }
  subst R. ring.
Qed.
Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_2 : gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Z_land_m1_l.
  pose proof (unsigned_Lastnbits_range
    (unsigned_last_nbits
       (nl -
        unsigned_last_nbits
          (unsigned_last_nbits
             (unsigned_last_nbits (w1_value + (nh + 1)) 32 + 1) 32 *
           d) 32) 32 + d) 32 ltac:(lia)) as Hr.
  change (2 ^ 32) with 4294967296 in Hr.
  change UINT_MOD with 4294967296 in *.
  change (4294967296 ÷ 2) with 2147483648 in *.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_3 : gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | |- unsigned_last_nbits ?q 32 <= UINT_MAX =>
      pose proof (unsigned_Lastnbits_range q 32 ltac:(lia)) as Hq
  end.
  change UINT_MAX with 4294967295.
  change (2 ^ 32) with 4294967296 in Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_4 : gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  match goal with
  | |- 0 <= unsigned_last_nbits ?q 32 =>
      pose proof (unsigned_Lastnbits_range q 32 ltac:(lia)) as Hq
  end.
  change (2 ^ 32) with 4294967296 in Hq.
  lia.
Qed.

Lemma proof_of_gmp_udiv_qrnnd_preinv_return_wit_4 : gmp_udiv_qrnnd_preinv_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_1.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_2.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_3.
  - Goal_apply proof_of_gmp_udiv_qrnnd_preinv_return_wit_4_split_goal_4.
Qed.
