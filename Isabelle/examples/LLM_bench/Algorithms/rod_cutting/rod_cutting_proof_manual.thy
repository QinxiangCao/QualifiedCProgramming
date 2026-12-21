theory rod_cutting_proof_manual
  imports rod_cutting_goal rod_cutting_proof_auto

  rod_cutting_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: rod_cutting_goal.rod_cutting_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma selected_size_int:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_int = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_rod_cutting_safety_wit_6_split_goal_1: "vc.rod_cutting_safety_wit_6_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for price p n revenue j i best
  proof -
    have B: "Znth i price 0 + Znth (j-i) revenue 0 \<le> j*1000000"
      using candidate_bounds__rod_cutting_all[OF H(3,4,7,1,13)] by (blast 6)
    have J: "j \<le> 1000" using H(2,6) by linarith
    have C: "Znth i price 0 + Znth (j-i) revenue 0 \<le> (2147483647::int)"
      using B J by linarith
    show ?thesis using C
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_rod_cutting_safety_wit_6_split_goal_2: "vc.rod_cutting_safety_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for price p n revenue j i best
  proof -
    have B: "0 \<le> Znth i price 0 + Znth (j-i) revenue 0"
      using candidate_bounds__rod_cutting_all[OF H(3,4,7,1,13)] by (blast 6)
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_rod_cutting_entail_wit_2_split_goal_1: "vc.rod_cutting_entail_wit_2_split_goal_1"
  by blast
*)

lemma proof_of_rod_cutting_entail_wit_2_split_goal_1: "vc.rod_cutting_entail_wit_2_split_goal_1"
  unfolding RodCutScanBest_def MaxMin.max_value_of_subset_def MaxMin.max_object_of_subset_def
  by (auto; linarith)

lemma proof_of_rod_cutting_entail_wit_3_1_split_goal_1: "vc.rod_cutting_entail_wit_3_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for price n revenue j i best
  proof -
    have OLD: "MaxMin.max_value_of_subset_with_default (\<le>) (\<lambda>piece. 1 \<le> piece \<and> piece < i)
      (\<lambda>piece. Znth piece price 0 + Znth (j-piece) revenue 0) 0 best"
      using H(13) by (simp add: rod_cut_scan_best_default_iff)
    have NEXT: "(best \<le> Znth i price 0 + Znth (j-i) revenue 0 \<and>
      Znth i price 0 + Znth (j-i) revenue 0 = Znth i price 0 + Znth (j-i) revenue 0) \<or>
      (Znth i price 0 + Znth (j-i) revenue 0 \<le> best \<and>
      Znth i price 0 + Znth (j-i) revenue 0 = best)" using H(1) by simp
    show ?thesis using rod_cut_scan_best_step__scan_transitions[OF H(8) OLD NEXT]
      by (simp add: rod_cut_scan_best_default_iff)
  qed
  done

lemma proof_of_rod_cutting_entail_wit_3_1_split_goal_2: "vc.rod_cutting_entail_wit_3_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for price n revenue j i best
    using candidate_bounds__rod_cutting_all[OF H(4,5,8,2,14)] by simp
  done

lemma proof_of_rod_cutting_entail_wit_3_2_split_goal_1: "vc.rod_cutting_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for price n revenue j i best
  proof -
    have OLD: "MaxMin.max_value_of_subset_with_default (\<le>) (\<lambda>piece. 1 \<le> piece \<and> piece < i)
      (\<lambda>piece. Znth piece price 0 + Znth (j-piece) revenue 0) 0 best"
      using H(13) by (simp add: rod_cut_scan_best_default_iff)
    have NEXT: "(best \<le> Znth i price 0 + Znth (j-i) revenue 0 \<and> best = Znth i price 0 + Znth (j-i) revenue 0) \<or>
      (Znth i price 0 + Znth (j-i) revenue 0 \<le> best \<and> best=best)" using H(1) by simp
    show ?thesis using rod_cut_scan_best_step__scan_transitions[OF H(8) OLD NEXT]
      by (simp add: rod_cut_scan_best_default_iff)
  qed
  done





lemma proof_of_rod_cutting_entail_wit_5_split_goal_1: "vc.rod_cutting_entail_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for price n revenue j
  proof -
    have B: "0 \<le> n \<and> n < j" using H(1,5,6) by linarith
    have R: "RodCutOptimalRevenue price n (Znth n revenue 0)"
      using H(7) B unfolding RodCutRevenueTable_def by (blast 6)
    show ?thesis using R
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_rod_cutting_entail_wit_5_split_goal_spatial: "vc.rod_cutting_entail_wit_5_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for price n revenue j
  proof -
    have B: "0 \<le> j" "j \<le> 1001" using H(2,5,6) by linarith+
    note W = IntArray.seg_to_undef_seg[of _ 0 j revenue]
    note M = IntArray.undef_seg_merge_to_undef_full[of 0 j 1001, OF B]
    show ?thesis using W M
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by (auto; blast 6)
  qed
  done

lemma proof_of_rod_cutting_safety_wit_6 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_safety_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for price p n revenue j i best
  proof -
    note A = proof_of_rod_cutting_safety_wit_6_split_goal_1[THEN spec[where x="price"],
      THEN spec[where x="p"],
      THEN spec[where x="n"],
      THEN spec[where x="revenue"],
      THEN spec[where x="j"],
      THEN spec[where x="i"],
      THEN spec[where x="best"],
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
      THEN mp[OF _ H(13)]]
    note B = proof_of_rod_cutting_safety_wit_6_split_goal_2[THEN spec[where x="price"],
      THEN spec[where x="p"],
      THEN spec[where x="n"],
      THEN spec[where x="revenue"],
      THEN spec[where x="j"],
      THEN spec[where x="i"],
      THEN spec[where x="best"],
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
      THEN mp[OF _ H(13)]]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

lemma proof_of_rod_cutting_entail_wit_1 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_1"
  unfolding selected_size_int
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for price_l price n
  proof -
    have TABLE: "RodCutRevenueTable price_l [0] 1"
    proof (unfold RodCutRevenueTable_def, intro allI impI)
      fix k::int assume K: "0 \<le> k \<and> k < 1"
      have E: "k=0" using K by linarith
      show "RodCutOptimalRevenue price_l k (Znth k [0] 0)"
        unfolding E by (simp add: Positional.Znth0_cons rod_cut_optimal_revenue_zero__boundary_states)
    qed
    have BOUND: "\<forall>k::int. 0 \<le> k \<and> k < 1 \<longrightarrow> 0 \<le> Znth k [0::int] 0 \<and> Znth k [0::int] 0 \<le> k*1000000"
      by (auto simp: Positional.Znth_def; linarith)
    let ?rev = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue''"
    note CELL = IntArray.seg_single[of ?rev 0 "0::int", unfolded StoreIntAsElement_Internal.cell_def StoreIntAsElement_Internal.sizeA_def, simplified]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def
        StoreIntAsElement_Internal.cell_def StoreIntAsElement_Internal.sizeA_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (elim exE conjE)
      subgoal premises Q for m ab c a b
      proof -
        have J1: "FunAssertion.SL.join a b ab" using Q by (blast 6)
        have J2: "FunAssertion.SL.join ab c m" using Q by (blast 6)
        have JB: "FunAssertion.SL.join b a ab" by (rule SimpleCSeparationLogic.source_function_memory.join_comm[OF J1])
        obtain ac where AC: "FunAssertion.SL.join a c ac"
          "FunAssertion.SL.join b ac m" using SimpleCSeparationLogic.source_function_memory.join_assoc[OF JB J2] by (blast 6)
        have CA: "FunAssertion.SL.join c a ac" by (rule SimpleCSeparationLogic.source_function_memory.join_comm[OF AC(1)])
        have OUT: "FunAssertion.SL.join ac b m" by (rule SimpleCSeparationLogic.source_function_memory.join_comm[OF AC(2)])
        have ZERO: "a \<in> IntArray.seg ?rev 0 1 [0]"
          using Q CELL[unfolded DerivedNamesSig.derivable1_def] by auto
        show ?thesis
          apply (rule exI[where x="[0]"])
          apply (rule conjI)
          subgoal using H TABLE BOUND by auto
          apply (rule exI[where x=ac])
          apply (rule exI[where x=b])
          apply (rule conjI[OF OUT])
          apply (rule conjI)
          subgoal
            apply (rule exI[where x=c])
            apply (rule exI[where x=a])
            by (rule conjI[OF CA conjI[OF Q(2) ZERO]])
          by (rule Q(5))
      qed
      done
  qed
  done

lemma proof_of_rod_cutting_entail_wit_2 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_rod_cutting_entail_wit_2_split_goal_1[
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
      THEN mp[OF _ H(8)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_rod_cutting_entail_wit_3_1 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for price n revenue j i best
  proof -
    note A = proof_of_rod_cutting_entail_wit_3_1_split_goal_1[THEN spec[where x="price"],
      THEN spec[where x="n"],
      THEN spec[where x="revenue"],
      THEN spec[where x="j"],
      THEN spec[where x="i"],
      THEN spec[where x="best"],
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
      THEN mp[OF _ H(14)]]
    note B = proof_of_rod_cutting_entail_wit_3_1_split_goal_2[THEN spec[where x="price"],
      THEN spec[where x="n"],
      THEN spec[where x="revenue"],
      THEN spec[where x="j"],
      THEN spec[where x="i"],
      THEN spec[where x="best"],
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
      THEN mp[OF _ H(14)]]
    show ?thesis using A B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_rod_cutting_entail_wit_3_2 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for price n revenue j i best
  proof -
    note A = proof_of_rod_cutting_entail_wit_3_2_split_goal_1[THEN spec[where x="price"],
      THEN spec[where x="n"],
      THEN spec[where x="revenue"],
      THEN spec[where x="j"],
      THEN spec[where x="i"],
      THEN spec[where x="best"],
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
      THEN mp[OF _ H(14)]]
    show ?thesis using A
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_rod_cutting_entail_wit_4 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for price_l price_pre n_pre revenue_l_2 j i best
  proof -
  have IJ: "i=j+1" using H(1,8) by linarith
  have NEXT: "1 \<le> j+1" "j+1 \<le> n_pre+1" using H(5,6) by linarith+
  have PRICE: "0 \<le> Znth j price_l 0"
    using H(3) by (auto simp: Positional.Znth_def list_all_iff)
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    apply (unfold DerivedNamesSig.derivable1_def)
    apply (intro allI impI)
    subgoal premises M for m
    proof -
    obtain su p s u where SPATIAL:
      "FunAssertion.SL.join su p m" "FunAssertion.SL.join s u su"
      "s \<in> IntArray.seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue'') 0 (j+1) (revenue_l_2@[best])"
      "u \<in> IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue'') (j+1) 1001"
      "p \<in> IntArray.full price_pre (n_pre+1) price_l"
      using M unfolding DerivedNamesSig.sepcon_def by (blast 6)
    have LEN_FACT: "DerivedNamesSig.derivable1
      (IntArray.seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue'') 0 (j+1) (revenue_l_2@[best]))
      (DerivedNamesSig.coq_prop (Zlength (revenue_l_2@[best]) = j+1-0))"
      by (rule rules.IntArray.seg_Zlength)
    have PURE_SIZE: "s \<in> DerivedNamesSig.coq_prop (Zlength (revenue_l_2@[best]) = j+1-0)"
      using LEN_FACT SPATIAL(3) unfolding DerivedNamesSig.derivable1_def by (blast 6)
    have SIZE: "Zlength revenue_l_2 = j"
      using PURE_SIZE unfolding DerivedNamesSig.coq_prop_def by (auto split: if_splits)
    have TABLE: "RodCutRevenueTable price_l (revenue_l_2@[best]) (j+1)"
      by (rule rod_cut_revenue_table_snoc__table_extension[OF H(5) SIZE PRICE H(11)])
        (use H(12) IJ in simp)
    have BOUNDS: "\<forall>k::int. 0 \<le> k \<and> k < j+1 \<longrightarrow>
      0 \<le> Znth k (revenue_l_2@[best]) 0 \<and> Znth k (revenue_l_2@[best]) 0 \<le> k*1000000"
      by (rule rod_cut_prefix_bounds_snoc__rod_cutting_all[OF H(5) SIZE H(9,10,13)])
    have JUS: "FunAssertion.SL.join u s su" by (rule PrimitiveRuleSig.join_comm[OF PR SPATIAL(2)])
    obtain sp where SP: "FunAssertion.SL.join s p sp" "FunAssertion.SL.join u sp m"
      using PrimitiveRuleSig.join_assoc[OF PR JUS SPATIAL(1)] by (blast 6)
    have JPS: "FunAssertion.SL.join p s sp" by (rule PrimitiveRuleSig.join_comm[OF PR SP(1)])
    have JSPU: "FunAssertion.SL.join sp u m" by (rule PrimitiveRuleSig.join_comm[OF PR SP(2)])
    have REORDER: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join
        (IntArray.full price_pre (n_pre+1) price_l)
        (IntArray.seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue'') 0 (j+1) (revenue_l_2@[best])))
      (IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''revenue'') (j+1) 1001)"
      unfolding DerivedNamesSig.sepcon_def
      using JPS JSPU SPATIAL(3-5) by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.exp_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="revenue_l_2@[best]"])
      using H(2-4) NEXT TABLE BOUNDS REORDER
      by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def split: if_splits)
    qed
    done
  qed
  done

lemma proof_of_rod_cutting_entail_wit_5 [rod_cutting_goal_vc_proofs]: "vc.rod_cutting_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for price n revenue j
  proof -
    note A = proof_of_rod_cutting_entail_wit_5_split_goal_1[THEN spec, where x=price, THEN spec, where x=n, THEN spec, where x=revenue, THEN spec, where x=j]
    note B = proof_of_rod_cutting_entail_wit_5_split_goal_spatial[THEN spec, where x=price, THEN spec, where x=n, THEN spec, where x=revenue, THEN spec, where x=j]
    note A' = A[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8)]
    note B' = B[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8)]
    show ?thesis using A' B' unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

end

end
