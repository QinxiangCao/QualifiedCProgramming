theory P011_765A_neverending_competitions_proof_manual
  imports P011_765A_neverending_competitions_goal P011_765A_neverending_competitions_proof_auto "Strategy_array2.array2_strategy_proof" "Strategy_array2_char.array2_char_strategy_proof" "Strategy_array2_ext.array2_ext_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P011_765A_neverending_competitions_goal.P011_765A_neverending_competitions_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for home flights rows n default
  proof -
    have pre0: "Pre home flights" by (fact h(6))
    obtain current where itinerary: "ItineraryEndsAt home flights current"
      using pre0 unfolding Pre_def by blast
    have alternating: "list_all (\<lambda>f.
        (fst f = home \<and> snd f \<noteq> home) \<or>
        (fst f \<noteq> home \<and> snd f = home)) flights"
      using pre0 unfolding Pre_def list_all_iff by auto
    have parity: "current = home \<longleftrightarrow> Zlength flights mod 2 = 0"
      by (rule itinerary_endpoint_parity__return_parity[OF alternating itinerary])
    have odd_length: "Zlength flights mod 2 \<noteq> 0"
      using h(1) h(7) by (simp add: and_one_eq)
    have away: "current \<noteq> home" using parity odd_length by blast
    show ?thesis using away itinerary unfolding Spec_def by auto
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for home flights rows n default
  proof -
    have pre0: "Pre home flights" by (fact h(6))
    obtain current where itinerary: "ItineraryEndsAt home flights current"
      using pre0 unfolding Pre_def by blast
    have alternating: "list_all (\<lambda>f.
        (fst f = home \<and> snd f \<noteq> home) \<or>
        (fst f \<noteq> home \<and> snd f = home)) flights"
      using pre0 unfolding Pre_def list_all_iff by auto
    have parity: "current = home \<longleftrightarrow> Zlength flights mod 2 = 0"
      by (rule itinerary_endpoint_parity__return_parity[OF alternating itinerary])
    have even_length: "Zlength flights mod 2 = 0"
      using h(1) h(7) by (simp add: and_one_eq)
    have returned_home: "current = home" using parity even_length by blast
    show ?thesis using itinerary returned_home unfolding Spec_def by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P011_765A_neverending_competitions_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for home flights rows n default
  proof -
    note split_fact = proof_of_solver_return_wit_1_split_goal_1
      [rule_format(no_asm)]
    have result0: "Spec home flights [99, 111, 110, 116, 101, 115, 116]"
      by (rule split_fact[OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9)])
    show ?thesis using result0
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P011_765A_neverending_competitions_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for home flights rows n default
  proof -
    note split_fact = proof_of_solver_return_wit_2_split_goal_1
      [rule_format(no_asm)]
    have result0: "Spec home flights [104, 111, 109, 101]"
      by (rule split_fact[OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9)])
    show ?thesis using result0
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
