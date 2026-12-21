theory P004_2008B_square_or_not_proof_manual
  imports P004_2008B_square_or_not_goal P004_2008B_square_or_not_proof_auto

  P004_2008B_square_or_not_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P004_2008B_square_or_not_goal.P004_2008B_square_or_not_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

(* migrated to auto
lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by blast
*)

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  by auto

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_3_split_goal_2: "vc.solver_entail_wit_3_split_goal_2"
  by blast
*)

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  by auto

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_2: "vc.solver_entail_wit_4_split_goal_2"
  by blast
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_3: "vc.solver_entail_wit_4_split_goal_3"
  by blast
*)

lemma proof_of_solver_entail_wit_5_1_split_goal_1: "vc.solver_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_3_split_goal_1: "vc.solver_entail_wit_5_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_4_split_goal_1: "vc.solver_entail_wit_5_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_5_5_split_goal_1: "vc.solver_entail_wit_5_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
    by (rule row_index_bound__loop_bounds; use H in linarith)
  done

lemma proof_of_solver_entail_wit_6_split_goal_1: "vc.solver_entail_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j x y
  proof -
    have jr: "j = r" using H(1,13) by linarith
    show ?thesis
    proof (cases "x < i")
      case True
      then show ?thesis using H(14,16) by (blast 6)
    next
      case False
      have xi: "x = i" using False H(16) by linarith
      show ?thesis using H(15,16) jr xi by (blast 6)
    qed
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_6_split_goal_2: "vc.solver_entail_wit_6_split_goal_2"
  by blast
*)

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof (intro allI impI)
  fix bits n_pre r i
  assume h: "r \<le> i" "2 \<le> n_pre" "n_pre \<le> 200000"
    "Zlength bits = n_pre"
    "\<forall>k. 0 \<le> k \<and> k < n_pre \<longrightarrow> Znth k bits 0 = 48 \<or> Znth k bits 0 = 49"
    "Pre bits" "1 \<le> r" "r \<le> 447" "r*r = n_pre" "0 \<le> i" "i \<le> r"
    "\<forall>x y. (((0 \<le> x \<and> x < i) \<and> 0 \<le> y) \<and> y < r) \<longrightarrow>
      ((((x = 0 \<or> x = r-1) \<or> y = 0) \<or> y = r-1) \<and> Znth (x*r+y) bits 0 = 49) \<or>
      ((((x \<noteq> 0 \<and> x \<noteq> r-1) \<and> y \<noteq> 0) \<and> y \<noteq> r-1) \<and> Znth (x*r+y) bits 0 = 48)"
  have ir: "i = r" using h(1,11) by linarith
  have "BeautifulFlat r r bits"
    unfolding BeautifulFlat_def OnBorder_def
    using h(4,7,9,12) ir by auto
  then show "Spec bits 1" unfolding Spec_def by (blast 6)
qed

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_5_split_goal_1: "vc.solver_return_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_6_split_goal_1: "vc.solver_return_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have L: "Zlength bits = r*r" using H by linarith
    show ?thesis
      apply (rule mismatch_spec__square_results[OF L, where i=i and j=j])
      using H unfolding OnBorder_def by auto
  qed
  done

lemma proof_of_solver_return_wit_7_split_goal_1: "vc.solver_return_wit_7_split_goal_1"
  proof (intro allI impI)
  fix bits n_pre r
  assume h: "r*r \<noteq> n_pre" "n_pre < (r+1)*(r+1)" "2 \<le> n_pre" "n_pre \<le> 200000"
    "Zlength bits = n_pre"
    "\<forall>k. 0 \<le> k \<and> k < n_pre \<longrightarrow> Znth k bits 0 = 48 \<or> Znth k bits 0 = 49"
    "Pre bits" "0 \<le> r" "r \<le> 447" "r*r \<le> n_pre"
  have lower: "r*r < n_pre" using h(1,10) by linarith
  have "\<not> (\<exists>q. BeautifulFlat q q bits)"
  proof
    assume "\<exists>q. BeautifulFlat q q bits"
    then obtain q where q: "BeautifulFlat q q bits" by (blast 6)
    have qnonneg: "0 \<le> q" and qsq: "q*q = n_pre"
      using q h(5) unfolding BeautifulFlat_def by auto
    show False using no_square_between__square_results[OF h(8) lower h(2) qnonneg qsq] .
  qed
  then show "Spec bits 0" unfolding Spec_def by simp
qed

(* migrated to auto
lemma proof_of_solver_entail_wit_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def; blast)
  done
*)

lemma proof_of_solver_entail_wit_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_solver_entail_wit_3_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_solver_entail_wit_4_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_5_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + 0 < r * r"
      using proof_of_solver_entail_wit_5_1_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by (blast 6)
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "(r - 1) * r + j < r * r"
      using proof_of_solver_entail_wit_5_3_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by (blast 6)
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + (r - 1) < r * r"
      using proof_of_solver_entail_wit_5_4_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by (blast 6)
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_5 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_5_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have bound: "i * r + j < r * r"
      using proof_of_solver_entail_wit_5_5_split_goal_1[THEN spec[where x=bits], THEN spec[where x=n], THEN spec[where x=r],
        THEN spec[where x=i], THEN spec[where x=j]] H
      by (blast 6)
    show ?thesis
      using bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_6 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_solver_entail_wit_6_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_7_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_1"
  apply (rule disjI2)
  apply (intro allI impI)
  apply (rule qcp_pure_right[OF qcp_and_elim_right])
  apply (intro allI impI)
  subgoal premises H for bits n r i j y
  proof (cases "y = j")
    case True
    show ?thesis using H(1) H(6) True by auto
  next
    case False
    have "0 \<le> y \<and> y < j" using H(24) False by linarith
    then show ?thesis by (rule H(23)[rule_format])
  qed
  done

lemma proof_of_solver_entail_wit_7_2 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_2"
  apply (rule disjI2)
  apply (intro allI impI)
  apply (rule qcp_pure_right[OF qcp_and_elim_right])
  apply (intro allI impI)
  subgoal premises H for bits n r i j y
  proof (cases "y = j")
    case True
    show ?thesis using H(1) H(6) True by auto
  next
    case False
    have "0 \<le> y \<and> y < j" using H(22) False by linarith
    then show ?thesis by (rule H(21)[rule_format])
  qed
  done

lemma proof_of_solver_entail_wit_7_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_3"
  apply (rule disjI2)
  apply (intro allI impI)
  apply (rule qcp_pure_right[OF qcp_and_elim_right])
  apply (intro allI impI)
  subgoal premises H for bits n r i j y
  proof (cases "y = j")
    case True
    show ?thesis using H(1) H(6) True by auto
  next
    case False
    have "0 \<le> y \<and> y < j" using H(23) False by linarith
    then show ?thesis by (rule H(22)[rule_format])
  qed
  done

lemma proof_of_solver_entail_wit_7_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_entail_wit_7_4"
  apply (rule disjI2)
  apply (intro allI impI)
  apply (rule qcp_pure_right[OF qcp_and_elim_right])
  apply (intro allI impI)
  subgoal premises H for bits n r i j y
  proof (cases "y = j")
    case True
    show ?thesis using H(1) H(6) True by auto
  next
    case False
    have "0 \<le> y \<and> y < j" using H(25) False by linarith
    then show ?thesis by (rule H(24)[rule_format])
  qed
  done

lemma proof_of_solver_return_wit_1 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bits n_pre r i
  proof -
    have S: "Spec bits 1"
      using proof_of_solver_return_wit_1_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_3 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_3_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_4 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_4_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_5 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_5_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_6 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for bits n r i j
  proof -
    have S: "Spec bits 0"
      apply (rule proof_of_solver_return_wit_6_split_goal_1[rule_format (no_asm), where n=n and bits=bits and j=j and i=i and r=r])
      by (fact H)+
    show ?thesis
      using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_return_wit_7 [P004_2008B_square_or_not_goal_vc_proofs]: "vc.solver_return_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bits n_pre r
  proof -
    have S: "Spec bits 0"
      using proof_of_solver_return_wit_7_split_goal_1[rule_format (no_asm), OF h] .
    show ?thesis using S
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end

