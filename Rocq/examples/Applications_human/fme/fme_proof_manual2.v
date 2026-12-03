From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.fme Require Import fme_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.fme Require Import fme_lib.
Import naive_C_Rules.
Local Open Scope sac.

From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual1.

Lemma proof_of_generate_new_constr_safety_wit_2 : generate_new_constr_safety_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pures.
  - dump_pre_spatial; left; lia.
  - dump_pre_spatial.
    assert (retval = 0 \/ retval <> 0) as Hretval_cases by lia.
    destruct Hretval_cases as [Hretval0 | Hretval_nonzero].
    + rewrite Hretval0 in PreH1.
      symmetry in PreH1.
      apply Z.gcd_eq_0_l in PreH1.
      lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_3 : generate_new_constr_safety_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pures.
  - dump_pre_spatial; left; lia.
  - dump_pre_spatial.
    assert (retval = 0 \/ retval <> 0) as Hretval_cases by lia.
    destruct Hretval_cases as [Hretval0 | Hretval_nonzero].
    + rewrite Hretval0 in PreH1.
      symmetry in PreH1.
      apply Z.gcd_eq_0_l in PreH1.
      lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_4 : generate_new_constr_safety_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pures.
  - dump_pre_spatial; left; lia.
  - dump_pre_spatial.
    assert (- coef_Znth cur_num c2 0 ÷ retval > 0).
    + apply gcd_quot_right_pos.
      exists (coef_Znth cur_num c1 0).
      lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_6 : generate_new_constr_safety_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (- coef_Znth cur_num c2 0 ÷ retval > 0).
  + apply gcd_quot_right_pos.
    exists (coef_Znth cur_num c1 0).
    lia.
  + split_pures.
    - dump_pre_spatial; left; lia.
    - dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_9 : generate_new_constr_safety_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  split_pures.
  - dump_pre_spatial; left; lia.
  - dump_pre_spatial.
    assert (coef_Znth cur_num c1 0 ÷ retval > 0).
    + apply gcd_quot_left_pos.
      exists (- coef_Znth cur_num c2 0).
      lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_11 : generate_new_constr_safety_wit_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (coef_Znth cur_num c1 0 ÷ retval > 0).
  + apply gcd_quot_left_pos.
    exists (- coef_Znth cur_num c2 0).
    lia.
  + split_pures.
    - dump_pre_spatial; left; lia.
    - dump_pre_spatial; lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_24 : generate_new_constr_safety_wit_24.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold in_int_range in PreH7.
  split_pures.
  all: dump_pre_spatial.
  all: specialize (PreH7 i_2 ltac:(lia)).
  all: lia.
Qed.

Lemma proof_of_generate_new_constr_safety_wit_25 : generate_new_constr_safety_wit_25.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold in_int_range in PreH6.
  split_pures.
  all: dump_pre_spatial.
  all: specialize (PreH6 i_2 ltac:(lia)).
  all: lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_2_split_goal_1 :
  generate_new_constr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst m1v m2v.
  unfold in_int_range.
  intros.
  lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_2_split_goal_2 :
  generate_new_constr_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst m1v m2v.
  unfold in_int_range.
  intros.
  lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_2_split_goal_3 :
  generate_new_constr_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst m1v m2v.
  apply gcd_quot_left_pos.
  exists (- coef_Znth cur_num c2 0).
  lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_2_split_goal_4 :
  generate_new_constr_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst m1v m2v.
  apply gcd_quot_right_pos.
  exists (coef_Znth cur_num c1 0).
  lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_2 : generate_new_constr_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_generate_new_constr_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_generate_new_constr_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_generate_new_constr_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_generate_new_constr_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_3_split_goal_1 :
  generate_new_constr_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold in_int_range.
  unfold in_int_range in PreH15.
  intros.
  assert (i0 < i \/ i0 >= i) as Hi_cases by lia.
  destruct Hi_cases.
  - apply PreH15.
    lia.
  - assert (i0 = i) as Hi_eq by lia.
    rewrite Hi_eq.
    assert (m2v * lb2 <= m2v * coef_Znth i c2 0 <= m2v * ub2) by nia.
    assert (-INT_MAX <= m2v * lb2 /\ m2v * ub2 <= INT_MAX).
    + split.
      * rewrite PreH13. apply Zquot.Z_mult_quot_ge. lia.
      * rewrite PreH12. apply Zquot.Z_mult_quot_le. lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_3_split_goal_2 :
  generate_new_constr_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold in_int_range.
  unfold in_int_range in PreH14.
  intros.
  assert (i0 < i \/ i0 >= i) as Hi_cases by lia.
  destruct Hi_cases.
  - apply PreH14.
    lia.
  - assert (i0 = i) as Hi_eq by lia.
    rewrite Hi_eq.
    assert (m1v * lb1 <= m1v * coef_Znth i c1 0 <= m1v * ub1) by nia.
    assert (-INT_MAX <= m1v * lb1 /\ m1v * ub1 <= INT_MAX).
    + split.
      * rewrite PreH11. apply Zquot.Z_mult_quot_ge. lia.
      * rewrite PreH10. apply Zquot.Z_mult_quot_le. lia.
    + lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_3 : generate_new_constr_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_generate_new_constr_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_generate_new_constr_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_4_split_goal_1 :
  generate_new_constr_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold generate_new_constraint_partial.
  split ; [ | split ; [ | split]] ; try auto.
  - assert (m1v * coef_Znth cur_num c1 0 = m2v * (- coef_Znth cur_num c2 0)).
    {
      subst m1v m2v.
      assert (retval > 0). {
        subst retval.
        pose proof Z.gcd_nonneg (coef_Znth cur_num c1 0) (- coef_Znth cur_num c2 0).
        destruct (Z.eq_dec (Z.gcd (coef_Znth cur_num c1 0) (- coef_Znth cur_num c2 0)) 0).
        + apply Z.gcd_eq_0_l in e. lia.
        + lia.
      }
      subst retval.
      repeat rewrite zdiv_equiv ; try lia.
      rewrite Z.gcd_comm.
      rewrite Z.gcd_div_swap.
      lia.
    }
    lia.
  - intros. lia.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_4_split_goal_2 :
  generate_new_constr_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = num + 1) as Hi by lia.
  rewrite Hi in PreH13.
  apply PreH13.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_4_split_goal_3 :
  generate_new_constr_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = num + 1) as Hi by lia.
  rewrite Hi in PreH12.
  apply PreH12.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_4 : generate_new_constr_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_generate_new_constr_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_generate_new_constr_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_generate_new_constr_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_generate_new_constr_entail_wit_5 : generate_new_constr_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct (Z.eq_dec i_2 0).
  {
    sep_apply IntArray.missing_i_merge_to_full; try lia.
    subst i_2.
    unfold coef_array at 5.
    unfold Constraint_list.
    Exists ({| const := (m2v * coef_Znth 0 c2 0 +
    m1v * coef_Znth 0 c1 0) ; coef := coef c3|}). simpl.
    unfold replace_Znth. simpl.
    Right.
    split_pure_spatial.
    - cancel.
    - repeat split_pures; dump_pre_spatial;
        try assumption; try reflexivity; try lia.
      + unfold generate_new_constraint_partial.
        split ; [ | split ; [ | split]] ; try auto.
        * assert (m1v * coef_Znth cur_num c1 0 = m2v * (- coef_Znth cur_num c2 0)).
          {
            subst m1v m2v.
            assert (retval > 0). {
              subst retval.
              pose proof Z.gcd_nonneg (coef_Znth cur_num c1 0) (- coef_Znth cur_num c2 0).
              destruct (Z.eq_dec (Z.gcd (coef_Znth cur_num c1 0) (- coef_Znth cur_num c2 0)) 0).
              - apply Z.gcd_eq_0_l in e. lia.
              - lia.
            }
            subst retval.
            repeat rewrite zdiv_equiv ; try lia.
            rewrite Z.gcd_comm.
            rewrite Z.gcd_div_swap.
            lia.
          }
          lia.
        * intros j Hj.
          assert (j = 0) by lia. subst.
          unfold coef_Znth, Constraint_list in PreH4, PreH3 ; simpl in PreH4, PreH3.
          unfold coef_Znth, Constraint_list. simpl.
          unfold Znth in * ; simpl in * ; lia.
      + unfold abs_in_int_range. intros j Hj.
        unfold coef_Znth, Constraint_list. simpl.
        unfold abs_in_int_range, coef_Znth, Constraint_list in PreH14 ; simpl in PreH14.
        unfold coef_Znth, Constraint_list in PreH4, PreH3 ; simpl in PreH4, PreH3.
        destruct (Z.eq_dec j 0).
        * subst. unfold Znth in *. simpl in *. lia.
        * specialize (PreH14 j (ltac:(lia))).
          unfold Znth in PreH14. unfold Znth.
          simpl. destruct (Zto_nat j) eqn : En; try lia.
          simpl in PreH14. lia.
  }
  {
    Exists (coef_replace_Znth i_2 (m2v * coef_Znth i_2 c2 0 + m1v * coef_Znth i_2 c1 0) c3).
    sep_apply coef_array_merge ; try (unfold NULL ; lia).
    prop_apply (coef_array_length res) ; try lia .
    Intros_p Hlen.
    split_pure_spatial.
    - normalize.
      repeat cancel.
    - repeat split_pures; dump_pre_spatial;
        try assumption; try reflexivity; try lia.
      + unfold generate_new_constraint_partial.
        unfold generate_new_constraint_partial in PreH12.
        destruct PreH12 as [Hmul [Hrange [Hbase Hstep]]].
        split ; [ | split ; [ | split]] ; try auto.
        intros j Hj.
        assert (j < i_2 \/ j >= i_2) as Hcase by lia.
        destruct Hcase as [Hlt | Hge].
        * assert (coef_Znth j c3 0 = m1v * coef_Znth j c1 0 + m2v * coef_Znth j c2 0)
            as Hcoef by (apply Hstep; split; lia).
          rewrite <-Hcoef.
          apply coef_replace_Znth_le.
          repeat split; lia.
        * assert (j = i_2) as Hi by lia.
          rewrite Hi.
          assert (m1v * coef_Znth i_2 c1 0 + m2v * coef_Znth i_2 c2 0 =
                  m2v * coef_Znth i_2 c2 0 + m1v * coef_Znth i_2 c1 0) as Hcomm by lia.
          rewrite Hcomm.
          apply coef_replace_Znth_eq.
          split; lia.
      + unfold abs_in_int_range.
        intros j Hj.
        assert (j = i_2 \/ j < i_2 \/ j > i_2) as Hcase by lia.
        destruct Hcase as [Hi | Hcase].
        * rewrite Hi.
          rewrite coef_replace_Znth_eq by (split; lia).
          lia.
        * destruct Hcase as [Hlt | Hgt].
          { rewrite coef_replace_Znth_le by (repeat split; lia).
            unfold abs_in_int_range in PreH14.
            pose proof PreH14 j.
            lia. }
          { rewrite coef_replace_Znth_ge by (repeat split; lia).
            unfold abs_in_int_range in PreH14.
            pose proof PreH14 j.
            lia. }
  }
Qed.

Lemma proof_of_generate_new_constr_return_wit_1 : generate_new_constr_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (coef_array_length r2); try (unfold NULL; lia).
  Exists c3.
  Intros_p Hlen2.
  prop_apply (coef_array_length r1); try (unfold NULL; lia).
  Intros_p Hlen1.
  prop_apply (coef_array_length res); try (unfold NULL; lia).
  Intros_p Hlen3.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    apply generate_new_constraint_complete; try lia.
    exists (num + 1), m1v, m2v.
    split.
    + lia.
    + split.
      * lia.
      * split.
        { lia. }
        { replace (num + 1) with i_2 by lia.
          exact PreH8. }
Qed.

Lemma proof_of_generate_new_constr_partial_solve_wit_11_pure : generate_new_constr_partial_solve_wit_11_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi_range: 0 <= i_2 /\ i_2 < num + 1) by lia.
  unfold in_int_range in PreH6, PreH7.
  pose proof (PreH6 i_2 Hi_range) as [Hr1lo Hr1hi].
  pose proof (PreH7 i_2 Hi_range) as [Hr2lo Hr2hi].
  repeat progress (split_pure_spatial || split_pures).
  all: try cancel.
  all: dump_pre_spatial; lia.
Qed.
