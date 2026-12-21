theory P021_602A_two_bases_proof_manual
  imports P021_602A_two_bases_goal P021_602A_two_bases_proof_auto

  P021_602A_two_bases_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P021_602A_two_bases_goal.P021_602A_two_bases_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_numeral_value_safety_wit_5_split_goal_1: "vc.numeral_value_safety_wit_5_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for digits d n b i v m
  proof -
    have digit: "0 <= Znth i digits 0 \<and> Znth i digits 0 < b"
      by (rule H(7)[THEN spec, THEN mp, OF conjI[OF H(8) H(1)]])
    have bounds: "v * b + Znth i digits 0 <= 9223372036854775807"
      by (rule bounds__numeral[OF H(1) H(3) H(8) H(4) H(5) H(11) H(12)
        conjunct1[OF digit] conjunct2[OF digit], THEN conjunct1])
    show ?thesis using bounds by simp
  qed
  done

lemma proof_of_numeral_value_safety_wit_5_split_goal_2: "vc.numeral_value_safety_wit_5_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for digits d n b i v m
  proof -
    have digit: "0 <= Znth i digits 0 \<and> Znth i digits 0 < b"
      by (rule H(7)[THEN spec, THEN mp, OF conjI[OF H(8) H(1)]])
    have bounds: "-9223372036854775808 <= v * b + Znth i digits 0"
      by (rule bounds__numeral[OF H(1) H(3) H(8) H(4) H(5) H(11) H(12)
        conjunct1[OF digit] conjunct2[OF digit], THEN conjunct2, THEN conjunct1])
    show ?thesis using bounds by simp
  qed
  done

lemma proof_of_numeral_value_safety_wit_6_split_goal_1: "vc.numeral_value_safety_wit_6_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for digits d n b i v m
  proof -
    have digit: "0 <= Znth i digits 0 \<and> Znth i digits 0 < b"
      by (rule H(7)[THEN spec, THEN mp, OF conjI[OF H(8) H(1)]])
    have bounds: "v * b <= 9223372036854775807"
      by (rule bounds__numeral[OF H(1) H(3) H(8) H(4) H(5) H(11) H(12)
        conjunct1[OF digit] conjunct2[OF digit], THEN conjunct2, THEN conjunct2, THEN conjunct1])
    show ?thesis using bounds by simp
  qed
  done

lemma proof_of_numeral_value_safety_wit_6_split_goal_2: "vc.numeral_value_safety_wit_6_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for digits d n b i v m
  proof -
    have digit: "0 <= Znth i digits 0 \<and> Znth i digits 0 < b"
      by (rule H(7)[THEN spec, THEN mp, OF conjI[OF H(8) H(1)]])
    have bounds: "-9223372036854775808 <= v * b"
      by (rule bounds__numeral[OF H(1) H(3) H(8) H(4) H(5) H(11) H(12)
        conjunct1[OF digit] conjunct2[OF digit], THEN conjunct2, THEN conjunct2, THEN conjunct2])
    show ?thesis using bounds by simp
  qed
  done

lemma proof_of_numeral_value_entail_wit_1_split_goal_1: "vc.numeral_value_entail_wit_1_split_goal_1"
  by (simp add: zpow_def)

lemma proof_of_numeral_value_entail_wit_1_split_goal_2: "vc.numeral_value_entail_wit_1_split_goal_2"
  by (simp add: numeral_def Positional.sublist_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_numeral_value_entail_wit_1_split_goal_3: "vc.numeral_value_entail_wit_1_split_goal_3"
  by blast
*)

lemma proof_of_numeral_value_entail_wit_2_split_goal_1: "vc.numeral_value_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises p for digits n b i v
  proof -
    have digit: "0 \<le> Znth i digits 0 \<and> Znth i digits 0 < b"
      by (rule p(7)[THEN spec, THEN mp, OF conjI[OF p(8) p(1)]])
    show ?thesis
      by (rule pow40_successor_bound__numeral_arithmetic; use p digit in auto)
  qed
  done

lemma proof_of_numeral_value_entail_wit_2_split_goal_2: "vc.numeral_value_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises p for digits n b i v
  proof -
    have bounds: "0 \<le> i \<and> i < Zlength digits" using p by linarith
    show ?thesis using numeral_sublist_succ__numeral_arithmetic[OF bounds, of b] p by simp
  qed
  done

lemma proof_of_numeral_value_return_wit_1_split_goal_1: "vc.numeral_value_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises p for digits n b i v
  proof -
    have endpoint: "i = Zlength digits" using p by linarith
    show ?thesis using p numeral_sublist_full__numeral_endpoints[of b digits] endpoint by simp
  qed
  done

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  unfolding P021_602A_two_bases_lib.Spec_def
  by (intro allI impI; force)

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  unfolding P021_602A_two_bases_lib.Spec_def
  by (intro allI impI; force)

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  unfolding P021_602A_two_bases_lib.Spec_def
  by (intro allI impI; force)

(* migrated from manual registration
lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1: "vc.solver_partial_solve_wit_1_pure_split_goal_1"
  apply (intro allI impI)
  subgoal premises prems
    using prems
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    by blast
  done
*)

(* migrated from manual registration
lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1: "vc.solver_partial_solve_wit_2_pure_split_goal_1"
  apply (intro allI impI)
  subgoal premises prems
    using prems
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
    by blast
  done
*)

lemma proof_of_numeral_value_safety_wit_5 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for digits d n b i v
  proof -
    note U = proof_of_numeral_value_safety_wit_5_split_goal_1[THEN spec[where x=digits], THEN spec[where x=d], THEN spec[where x=n],
      THEN spec[where x=b], THEN spec[where x=i], THEN spec[where x=v]]
    note L = proof_of_numeral_value_safety_wit_5_split_goal_2[THEN spec[where x=digits], THEN spec[where x=d], THEN spec[where x=n],
      THEN spec[where x=b], THEN spec[where x=i], THEN spec[where x=v]]
    show ?thesis using U L H
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def mem_Collect_eq)
  qed
  done

lemma proof_of_numeral_value_safety_wit_6 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_safety_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for digits d n b i v
  proof -
    note U = proof_of_numeral_value_safety_wit_6_split_goal_1[THEN spec[where x=digits], THEN spec[where x=d], THEN spec[where x=n],
      THEN spec[where x=b], THEN spec[where x=i], THEN spec[where x=v]]
    note L = proof_of_numeral_value_safety_wit_6_split_goal_2[THEN spec[where x=digits], THEN spec[where x=d], THEN spec[where x=n],
      THEN spec[where x=b], THEN spec[where x=i], THEN spec[where x=v]]
    show ?thesis using U L H
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def mem_Collect_eq)
  qed
  done

lemma proof_of_numeral_value_entail_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_numeral_value_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)]]
    note S1 = proof_of_numeral_value_entail_wit_1_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_numeral_value_entail_wit_2 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for digits n b i v
  proof -
    have s1: "v * b + Znth i digits 0 \<le> zpow 40 (i + 1) - 1"
      by (rule proof_of_numeral_value_entail_wit_2_split_goal_1[rule_format (no_asm), OF p])
    have s2: "v * b + Znth i digits 0 = numeral b (Positional.sublist 0 (i + 1) digits)"
      by (rule proof_of_numeral_value_entail_wit_2_split_goal_2[rule_format (no_asm), OF p])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using s1 s2 by auto
  qed
  done

lemma proof_of_numeral_value_return_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.numeral_value_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises p for digits n b i v
  proof -
    have s: "v = numeral b digits"
      by (rule proof_of_numeral_value_return_wit_1_split_goal_1[rule_format (no_asm), OF p])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      using s by simp
  qed
  done

lemma proof_of_solver_return_wit_1 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x y bx basey n m r r2
  proof -
    have S: "P021_602A_two_bases_lib.Spec bx basey x y 60"
      by (rule proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def S; blast 4)
  qed
  done

lemma proof_of_solver_return_wit_2 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x y bx basey n m r r2
  proof -
    have S: "P021_602A_two_bases_lib.Spec bx basey x y 62"
      by (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def S; blast 4)
  qed
  done

lemma proof_of_solver_return_wit_3 [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x y bx basey n m r r2
  proof -
    have S: "P021_602A_two_bases_lib.Spec bx basey x y 61"
      by (rule proof_of_solver_return_wit_3_split_goal_1[rule_format (no_asm), OF H])
    show ?thesis
      by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def S; blast 4)
  qed
  done

(* migrated from manual registration
lemma proof_of_solver_partial_solve_wit_1_pure [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_partial_solve_wit_1_pure"
  apply (rule disjI2)
  apply (rule proof_of_solver_partial_solve_wit_1_pure_split_goal_1)
  done
*)

(* migrated from manual registration
lemma proof_of_solver_partial_solve_wit_2_pure [P021_602A_two_bases_goal_vc_proofs]: "vc.solver_partial_solve_wit_2_pure"
  apply (rule disjI2)
  apply (rule proof_of_solver_partial_solve_wit_2_pure_split_goal_1)
  done
*)

end

end
