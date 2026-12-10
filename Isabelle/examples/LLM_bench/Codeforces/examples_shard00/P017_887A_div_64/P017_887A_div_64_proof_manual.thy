theory P017_887A_div_64_proof_manual
  imports P017_887A_div_64_goal P017_887A_div_64_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P017_887A_div_64_goal.P017_887A_div_64_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def P017_887A_div_64_lib.PrefixScan_def)

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49))))))"
  by blast

lemma proof_of_solver_entail_wit_2_1_split_goal_1: "vc.solver_entail_wit_2_1_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have scan_index: "i < Zlength source_text \<and> Znth i (source_text @ [0]) 0 = Znth i source_text 0"
      by (rule terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)])
    have inside: "0 \<le> i \<and> i < Zlength source_text" using h scan_index by auto
    have digit: "Znth i source_text 0 = 49" using h(1) scan_index by simp
    show ?thesis by (rule prefix_scan_append_one__prefix_scan_transitions[OF inside digit h(11)])
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_1_split_goal_2: "vc.solver_entail_wit_2_1_split_goal_2"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have "i < Zlength source_text" using terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)] by simp
    then show ?thesis by linarith
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have scan_index: "i < Zlength source_text \<and> Znth i (source_text @ [0]) 0 = Znth i source_text 0"
      by (rule terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)])
    have inside: "0 \<le> i \<and> i < Zlength source_text" using h scan_index by auto
    have bit: "Znth i source_text 0 = 48 \<or> Znth i source_text 0 = 49" using h(4) inside by blast
    have digit: "Znth i source_text 0 = 48" using h(1) scan_index bit by auto
    have seen: "seen_one = 1" using h(7,8,13) by linarith
    have scan: "PrefixScan (sublist 0 i source_text) 1 zeros" using h(11) seen by simp
    show ?thesis using prefix_scan_append_zero_seen__prefix_scan_transitions[OF inside digit scan] seen by simp
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have "i < Zlength source_text" using terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)] by simp
    then show ?thesis by linarith
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_3_split_goal_1: "vc.solver_entail_wit_2_3_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have scan_index: "i < Zlength source_text \<and> Znth i (source_text @ [0]) 0 = Znth i source_text 0"
      by (rule terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)])
    have inside: "0 \<le> i \<and> i < Zlength source_text" using h scan_index by auto
    have bit: "Znth i source_text 0 = 48 \<or> Znth i source_text 0 = 49" using h(4) inside by blast
    have digit: "Znth i source_text 0 = 48" using h(1) scan_index bit by auto
    have scan: "PrefixScan (sublist 0 i source_text) 0 zeros" using h(11,13) by simp
    show ?thesis by (rule prefix_scan_append_zero_unseen__prefix_scan_transitions[OF inside digit scan])
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_3_split_goal_2: "vc.solver_entail_wit_2_3_split_goal_2"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have "i < Zlength source_text" using terminator_nonzero_index__prefix_scan_transitions[OF bounds h(12)] by simp
    then show ?thesis by linarith
  qed
  done
qed

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have full: "sublist 0 i source_text = source_text"
      using terminator_full_prefix__final_spec[OF bounds h(4) h(12)] by blast
    have scan: "PrefixScan source_text seen_one zeros" using h(11) full by simp
    have impossible: "\<not> (\<exists>indices digits. ChosenBinaryDigits source_text indices digits \<and>
      BinaryValue digits > 0 \<and> 64 dvd BinaryValue digits)"
    proof
      assume "\<exists>indices digits. ChosenBinaryDigits source_text indices digits \<and>
        BinaryValue digits > 0 \<and> 64 dvd BinaryValue digits"
      then obtain indices digits where chosen: "ChosenBinaryDigits source_text indices digits"
        and pos: "BinaryValue digits > 0" and div: "64 dvd BinaryValue digits" by blast
      have "6 \<le> zeros"
        by (rule chosen_divisible64_forces_six_source_zeros__final_spec[OF h(4) chosen pos div scan])
      then show False using h(1) by simp
    qed
    show ?thesis using impossible by (simp add: Spec_def)
  qed
  done
qed

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have bounds: "0 \<le> i \<and> i \<le> Zlength source_text" using h by auto
    have full: "sublist 0 i source_text = source_text"
      using terminator_full_prefix__final_spec[OF bounds h(4) h(12)] by blast
    have scan: "PrefixScan source_text seen_one zeros" using h(11) full by simp
    obtain indices where chosen: "ChosenBinaryDigits source_text indices [49,48,48,48,48,48,48]"
      and val: "BinaryValue [49,48,48,48,48,48,48] = 64"
      using six_source_zeros_choose_64__final_spec[OF scan h(1)] by blast
    have witness: "\<exists>indices digits. ChosenBinaryDigits source_text indices digits \<and>
      BinaryValue digits > 0 \<and> 64 dvd BinaryValue digits"
      apply (rule exI[where x=indices])
      apply (rule exI[where x="[49,48,48,48,48,48,48]"])
      using chosen val by simp
    show ?thesis using witness by (simp add: Spec_def)
  qed
  done
qed

lemma proof_of_solver_entail_wit_1 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text
  proof -
    note first = proof_of_solver_entail_wit_1_split_goal_1[THEN spec, where x=source_text]
    show ?thesis
      using first h
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by blast
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have scan: "PrefixScan (sublist 0 (i+1) source_text) 1 zeros"
      by (rule proof_of_solver_entail_wit_2_1_split_goal_1[rule_format (no_asm), OF h])
    have bounds: "i+1 \<le> Zlength source_text"
      by (rule proof_of_solver_entail_wit_2_1_split_goal_2[rule_format (no_asm), OF h])
    show ?thesis using scan bounds by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_2 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have scan: "PrefixScan (sublist 0 (i+1) source_text) seen_one (zeros+1)"
      by (rule proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF h])
    have bounds: "i+1 \<le> Zlength source_text"
      by (rule proof_of_solver_entail_wit_2_2_split_goal_2[rule_format (no_asm), OF h])
    show ?thesis using scan bounds by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

lemma proof_of_solver_entail_wit_2_3 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_entail_wit_2_3"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    have scan: "PrefixScan (sublist 0 (i+1) source_text) 0 zeros"
      by (rule proof_of_solver_entail_wit_2_3_split_goal_1[rule_format (no_asm), OF h])
    have bounds: "i+1 \<le> Zlength source_text"
      by (rule proof_of_solver_entail_wit_2_3_split_goal_2[rule_format (no_asm), OF h])
    show ?thesis using scan bounds by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

lemma proof_of_solver_return_wit_1 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_return_wit_1"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    note split = proof_of_solver_return_wit_1_split_goal_1
    note at_text = spec[where x=source_text, OF split]
    note at_i = spec[where x=i, OF at_text]
    note at_seen = spec[where x=seen_one, OF at_i]
    note at_zeros = spec[where x=zeros, OF at_seen]
    have pure: "Spec source_text 0" using at_zeros h by blast
    show ?thesis using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

lemma proof_of_solver_return_wit_2 [P017_887A_div_64_goal_vc_proofs]: "vc.solver_return_wit_2"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for source_text i seen_one zeros
  proof -
    note split = proof_of_solver_return_wit_2_split_goal_1
    note at_text = spec[where x=source_text, OF split]
    note at_i = spec[where x=i, OF at_text]
    note at_seen = spec[where x=seen_one, OF at_i]
    note at_zeros = spec[where x=zeros, OF at_seen]
    have pure: "Spec source_text 1" using at_zeros h by blast
    show ?thesis using pure
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

end

end
