theory integer_divide_proof_manual
  imports integer_divide_goal integer_divide_proof_auto

  integer_divide_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: integer_divide_goal.integer_divide_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_divide_entail_wit_5_split_goal_1: "vc.divide_entail_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for original factors n i cnt
  proof -
    have distinct: "i \<noteq> n"
    proof
      assume "i = n"
      then have "zrem n i = 0"
        by (simp add: zrem_def signed_modulo_int_eq_modulo_int)
      with H(8) show False by contradiction
    qed
    show ?thesis using H(10,12,15) distinct by linarith
  qed
  done

lemma proof_of_divide_entail_wit_6_split_goal_1: "vc.divide_entail_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for original factors n i cnt
    by (rule factorization_progress_advance__progress_transitions[OF H(12) H(7) H(18)])
  done

lemma proof_of_divide_entail_wit_1 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for original n p
  proof -
    have FP: "FactorizationProgress original [] n 2"
      using H(1) unfolding FactorizationProgress_def by auto
    have SP: "DerivedNamesSig.derivable1 (IntArray.undef_full p original)
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.undef_seg p 0 1) (IntArray.undef_seg p 1 original))"
      by (rule IntArray.undef_full_split_to_undef_seg; use H(2) in auto)
    have E: "IntArray.seg p 1 1 [] = DerivedNamesSig.emp FunAssertion.SL.is_unit"
      using IntArray.seg_empty[of p 1 1]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
    have AE: "DerivedNamesSig.sepcon FunAssertion.SL.join
      (IntArray.undef_seg p 0 1) (DerivedNamesSig.emp FunAssertion.SL.is_unit)
      = IntArray.undef_seg p 0 1"
    proof (rule set_eqI)
      fix m
      obtain u where U: "FunAssertion.SL.is_unit u"
        and J: "FunAssertion.SL.join m u m"
        using FunAssertion.SL.unit_join[rule_format, of m] by (blast 6)
      show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.undef_seg p 0 1) (DerivedNamesSig.emp FunAssertion.SL.is_unit) \<longleftrightarrow>
          m \<in> IntArray.undef_seg p 0 1"
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
        using U J FunAssertion.SL.unit_spec by (blast 6)
    qed
    show ?thesis
      using SP FP H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto simp: E AE Positional.Zlength_def intro!: exI[where x="[]"])
  qed
  done

lemma proof_of_divide_entail_wit_3_1 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_3_1"
  by (intro allI impI; metis remainder_one__division zero_neq_one)

lemma proof_of_divide_entail_wit_3_2 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_3_2"
  apply (intro allI impI)
  subgoal premises H for original p factors n i cnt
  proof -
  have room: "cnt + 1 < original"
    using factorization_progress_room__progress_transitions[OF H(6,8,12)] H(11) by simp
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    using H room
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
      DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (simp add: sep_assoc__division[OF PR]
      sep_comm__division[OF PR] sep_left_comm__division[OF PR]; blast 6)
  qed
  done

lemma proof_of_divide_entail_wit_4_1 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_4_1"
  by (intro allI impI; metis remainder_one__division zero_neq_one)

lemma proof_of_divide_entail_wit_4_2 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_4_2"
  apply (intro allI impI)
  subgoal premises H for original p factors n i cnt
  proof -
  have progress_next: "FactorizationProgress original (factors @ [i]) (zquot n i) i"
    and cases: "zquot n i = 1 \<or> i \<le> zquot n i"
    using factorization_progress_extract__progress_transitions[OF H(9,11,13,6,17)] by auto
  have exact: "n = i * zquot n i"
    using zquot_rem_recompose[of n i] H(6) by (simp add: mult.commute)
  have ip: "0 < i" using H(11) by linarith
  have qp: "1 \<le> zquot n i"
  proof -
    have "0 < i * zquot n i" using exact H(9) by linarith
    then have "0 < zquot n i" using ip by (simp add: zero_less_mult_iff)
    then show ?thesis by linarith
  qed
  have qn: "zquot n i \<le> n"
    using mult_right_mono[OF H(11), of "zquot n i"] exact qp by linarith
  have qbound: "zquot n i \<le> original" using qn H(10) by linarith
  have len: "Zlength (factors @ [i]) = cnt + 1"
    using H(16) by (simp add: Positional.Zlength_def)
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
      DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    apply (simp only: mem_Collect_eq)
    apply (intro allI impI)
    subgoal premises R for m
    proof -
      have cnt_nonneg: "0 \<le> cnt + 1" using H(14) by linarith
      show ?thesis
      proof (cases "zquot n i = 1")
        case True
        show ?thesis
          apply (rule disjI1)
          apply (rule exI[where x="factors @ [i]"])
          using H qp qbound len progress_next R cnt_nonneg True
          by (simp add: sep_assoc__division[OF PR]
            sep_comm__division[OF PR] sep_left_comm__division[OF PR]
            add.assoc)
      next
        case False
        have iq: "i \<le> zquot n i" using cases False by (blast 6)
        show ?thesis
          apply (rule disjI2)
          apply (rule exI[where x="factors @ [i]"])
          using H qp qbound len progress_next R cnt_nonneg iq
          by (simp add: sep_assoc__division[OF PR]
            sep_comm__division[OF PR] sep_left_comm__division[OF PR]
            add.assoc)
      qed
    qed
    done
  qed
  done

lemma proof_of_divide_entail_wit_5 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for original factors n i cnt
  proof -
    note S = proof_of_divide_entail_wit_5_split_goal_1[
      THEN spec, of original, THEN spec, of factors, THEN spec, of n,
      THEN spec, of i, THEN spec, of cnt]
    have bound: "i < (2147483647::int)" by (rule S[rule_format, OF H])
    show ?thesis using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_divide_entail_wit_6 [integer_divide_goal_vc_proofs]: "vc.divide_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for original factors n i cnt
  proof -
    note S = proof_of_divide_entail_wit_6_split_goal_1[
      THEN spec, of original, THEN spec, of factors, THEN spec, of n,
      THEN spec, of i, THEN spec, of cnt]
    have progress: "FactorizationProgress original factors n (i + 1)"
      by (rule S[rule_format, OF H])
    show ?thesis using progress
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_divide_return_wit_1 [integer_divide_goal_vc_proofs]: "vc.divide_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for original p factors n i cnt
  proof -
    have PF: "PrimeFactorization original factors"
      by (rule factorization_progress_complete__final_result[OF H(4) _ H(12)]; use H(1) in auto)
    show ?thesis
      using PF H(11)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_divide_return_wit_2 [integer_divide_goal_vc_proofs]: "vc.divide_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for original p factors n i cnt
  proof -
    have PF: "PrimeFactorization original factors"
      by (rule factorization_progress_complete__final_result[OF H(5) _ H(13)]; use H(1) in auto)
    show ?thesis
      using PF H(12)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

end

end


