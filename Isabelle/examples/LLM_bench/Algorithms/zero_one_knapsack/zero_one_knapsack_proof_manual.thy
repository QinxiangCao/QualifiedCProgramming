theory zero_one_knapsack_proof_manual
  imports zero_one_knapsack_goal zero_one_knapsack_proof_auto

  zero_one_knapsack_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: zero_one_knapsack_goal.zero_one_knapsack_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_zeroOneKnapsack_safety_wit_22_split_goal_1: "vc.zeroOneKnapsack_safety_wit_22_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ws vs we va n C dp width i j
  proof -
    have V: "0 \<le> Positional.Znth (i-1) vs 0 \<and> Positional.Znth (i-1) vs 0 \<le> 10000"
      by (rule nth_zero_bounds__control_and_bounds[OF H(41,42)]) simp
    have D: "0 \<le> Positional.Znth ((i-1)*width+(j-Positional.Znth (i-1) ws 0)-0) dp 0 \<and>
      Positional.Znth ((i-1)*width+(j-Positional.Znth (i-1) ws 0)-0) dp 0 \<le> 4000000"
      by (rule nth_zero_bounds__control_and_bounds[OF H(43,44)]) simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using V D by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_safety_wit_22_split_goal_2: "vc.zeroOneKnapsack_safety_wit_22_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for ws vs we va n C dp width i j
  proof -
    have V: "0 \<le> Positional.Znth (i-1) vs 0 \<and> Positional.Znth (i-1) vs 0 \<le> 10000"
      by (rule nth_zero_bounds__control_and_bounds[OF H(41,42)]) simp
    have D: "0 \<le> Positional.Znth ((i-1)*width+(j-Positional.Znth (i-1) ws 0)-0) dp 0 \<and>
      Positional.Znth ((i-1)*width+(j-Positional.Znth (i-1) ws 0)-0) dp 0 \<le> 4000000"
      by (rule nth_zero_bounds__control_and_bounds[OF H(43,44)]) simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using V D by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_3_split_goal_1: "vc.zeroOneKnapsack_entail_wit_3_split_goal_1"
  by (intro allI impI; rule knapsack_flat_index_bounds__control_and_bounds; assumption)

lemma proof_of_zeroOneKnapsack_entail_wit_4_split_goal_1: "vc.zeroOneKnapsack_entail_wit_4_split_goal_1"
  by (intro allI impI; simp only: algebra_simps; linarith)

lemma proof_of_zeroOneKnapsack_entail_wit_5_split_goal_1: "vc.zeroOneKnapsack_entail_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ws vs n C dp width i j
  proof -
    have W: "list_all ((\<le>) (1::int)) ws" using H by (blast 6)
    have N: "0 \<le> Positional.Znth (i-1) ws 0"
      by (rule nth_zero_nonnegative__control_and_bounds[OF W]) simp
    show ?thesis using H N by (simp only: algebra_simps; linarith)
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_9_split_goal_spatial: "vc.zeroOneKnapsack_entail_wit_9_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for weights vals n cap dp width
  proof -
    have lo: "0 \<le> (n+1)*(cap+1)"
      using H by (intro mult_nonneg_nonneg) linarith+
    have hi: "(n+1)*(cap+1) \<le> 90601"
    proof -
      have "(n+1)*(cap+1) \<le> 301*301"
        by (rule mult_mono) (use H in linarith)+
      then show ?thesis by simp
    qed
    have weaken: "DerivedNamesSig.derivable1 (IntArray.full (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') ((n+1)*(cap+1)) dp)
        (IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') 0 ((n+1)*(cap+1)))"
      using IntArray.full_to_undef_full[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" "(n+1)*(cap+1)" dp]
        IntArray.undef_full_to_undef_seg[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" "(n+1)*(cap+1)"]
      unfolding DerivedNamesSig.derivable1_def by (blast 6)
    have merge: "DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') 0 ((n+1)*(cap+1)))
          (IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') ((n+1)*(cap+1)) 90601))
        (IntArray.undef_full (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') 90601)"
      using IntArray.undef_seg_merge_to_undef_full[OF lo hi, of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')"] by simp
    show ?thesis
      using weaken merge
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
      by (blast 6)
  qed
  done

lemma proof_of_zeroOneKnapsack_safety_wit_22 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_safety_wit_22"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note A = proof_of_zeroOneKnapsack_safety_wit_22_split_goal_1
      [rule_format, OF H]
    note B = proof_of_zeroOneKnapsack_safety_wit_22_split_goal_2
      [rule_format, OF H]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_1 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights_l values_l weights_pre values_pre n_pre capacity_pre
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    have B0: "0 \<le> (n_pre+1)*(capacity_pre+1)"
      by (rule mult_nonneg_nonneg) (use H(1,3) in linarith)+
    have B1: "(n_pre+1)*(capacity_pre+1) \<le> 301*301"
      by (rule mult_mono) (use H(1-4) in linarith)+
    have P: "KnapsackRowsDone weights_l values_l capacity_pre ([]::int list) 0"
      unfolding KnapsackRowsDone_def KnapsackTablePrefix_def by (auto; linarith)
    note F = IntArray.undef_full_to_undef_seg[where x="(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" and n=90601]
    note S = IntArray.undef_seg_split_to_undef_seg[OF B0 B1[simplified], where x="(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')"]
    note E = equiv_sets__control_and_bounds[OF IntArray.seg_empty[where x="(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" and lo=0 and hi=0],
      simplified DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def]
    show ?thesis unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        note T = frame_first_of_three__control_and_bounds[OF F S M]
        show ?thesis unfolding DerivedNamesSig.exp_def
          apply (rule CollectI)
          apply (rule exI[where x="[]::int list"])
          using T H P
          by (simp add: E DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            sep_assoc__control_and_bounds[OF PR] sep_comm__control_and_bounds[OF PR]
            sep_left_comm__control_and_bounds[OF PR] sep_unit__control_and_bounds[OF PR]
            sep_unit_left__control_and_bounds[OF PR])
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_2 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights_l values_l weights_pre values_pre n_pre capacity_pre dp_l_2 width i
  proof -
    have P: "KnapsackRowProgress weights_l values_l capacity_pre dp_l_2 i 0"
      by (rule KnapsackRowsDone_to_RowProgress0[OF H(5) H(14)])
    show ?thesis using H P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto intro!: exI[where x=dp_l_2])
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_3 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note B = proof_of_zeroOneKnapsack_entail_wit_3_split_goal_1
      [rule_format, OF H]
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_4 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note B = proof_of_zeroOneKnapsack_entail_wit_4_split_goal_1
      [rule_format, OF H]
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_5 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note B = proof_of_zeroOneKnapsack_entail_wit_5_split_goal_1
      [rule_format, OF H]
    show ?thesis using B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_6_1 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_6_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights_l values_l weights_pre values_pre n_pre capacity_pre dp_l_2 width i j
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    show ?thesis unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        have LW: "Zlength weights_l=n_pre"
          by (rule pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF sep_pure_right__cell_recurrence[OF
            IntArray.full_Zlength[where x=weights_pre and n=n_pre and xs=weights_l]]]] M])
        have LV: "Zlength values_l=n_pre"
          by (rule pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_right__cell_recurrence[OF
            IntArray.full_Zlength[where x=values_pre and n=n_pre and xs=values_l]]] M])
        have LD: "Zlength (dp_l_2@[0]) = i*width+j+1"
          using pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF IntArray.seg_Zlength[where x="(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')"
            and lo=0 and hi="i*width+j+1" and xs="dp_l_2@[0]"]]]]] M] by simp
        have L: "Zlength dp_l_2=i*(capacity_pre+1)+j" using LD H(15) by (simp add: Zlength_def)
        have EL: "Zlength weights_l=Zlength values_l" using LW LV by simp
        have C: "KnapsackCellCorrect weights_l values_l i j 0"
          using KnapsackCellCorrect_row0_zero[OF H(22) EL] H(1) by simp
        have P: "KnapsackRowProgress weights_l values_l capacity_pre (dp_l_2@[0]) i (j+1)"
          by (rule KnapsackRowProgress_append_cell_recurrence[OF conjI[OF H(22) H(14)] H(29) L C])
        show ?thesis unfolding DerivedNamesSig.exp_def
          apply (rule CollectI)
          apply (rule exI[where x="dp_l_2@[0]"])
          using M H P
          by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def algebra_simps
            sep_assoc__cell_recurrence[OF PR] sep_comm__cell_recurrence[OF PR]
            sep_left_comm__cell_recurrence[OF PR])
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_6_2 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_6_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights_l values_l weights_pre values_pre n_pre capacity_pre dp_l_2 width i j
  proof -
    have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    show ?thesis unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
        have LW: "Zlength weights_l=n_pre"
          by (rule pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF sep_pure_right__cell_recurrence[OF
            IntArray.full_Zlength[where x=weights_pre and n=n_pre and xs=weights_l]]]] M])
        have LV: "Zlength values_l=n_pre"
          by (rule pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_right__cell_recurrence[OF
            IntArray.full_Zlength[where x=values_pre and n=n_pre and xs=values_l]]] M])
        have LD: "Zlength (dp_l_2@[0]) = i*width+j+1"
          using pure_member__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF sep_pure_left__cell_recurrence[OF
            sep_pure_left__cell_recurrence[OF IntArray.seg_Zlength[where x="(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')"
            and lo=0 and hi="i*width+j+1" and xs="dp_l_2@[0]"]]]]] M] by simp
        have L: "Zlength dp_l_2=i*(capacity_pre+1)+j" using LD H(16) by (simp add: Zlength_def)
        have W: "\<forall>k. 0 \<le> k \<and> k<i \<longrightarrow> 1 \<le> Znth k weights_l 0"
        proof (intro allI impI)
          fix k assume K: "0 \<le> k \<and> k<i"
          have KR: "0 \<le> k \<and> k<Zlength weights_l" using K H(22) LW by linarith
          have NK: "nat k<length weights_l" using KR unfolding Zlength_def
            by (auto simp: nat_less_iff)
          have MEM: "weights_l ! nat k \<in> set weights_l" by (rule nth_mem[OF NK])
          have "1 \<le> weights_l ! nat k" using H(25) MEM by (auto simp: list_all_iff)
          then show "1 \<le> Znth k weights_l 0" using NK by (simp add: Positional.Znth_def)
        qed
        have IR: "0 \<le> i \<and> i \<le> Zlength weights_l" using H(21,22) LW by simp
        have EL: "Zlength weights_l=Zlength values_l" using LW LV by simp
        have C: "KnapsackCellCorrect weights_l values_l i j 0"
          using KnapsackCellCorrect_col0_zero[OF IR EL W] H(1) by simp
        have P: "KnapsackRowProgress weights_l values_l capacity_pre (dp_l_2@[0]) i (j+1)"
          by (rule KnapsackRowProgress_append_cell_recurrence[OF conjI[OF H(23) H(15)] H(30) L C])
        show ?thesis unfolding DerivedNamesSig.exp_def
          apply (rule CollectI)
          apply (rule exI[where x="dp_l_2@[0]"])
          using M H P
          by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def algebra_simps
            sep_assoc__cell_recurrence[OF PR] sep_comm__cell_recurrence[OF PR]
            sep_left_comm__cell_recurrence[OF PR])
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_6_3 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_6_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights vals wp vp n C dp width i j
  proof -
    let ?base = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"
    let ?w = "Znth (i-1) weights 0"
    let ?v = "Znth (i-1) vals 0"
    let ?without = "Znth ((i-1)*width+j) dp 0"
    let ?prev = "Znth ((i-1)*width+(j-?w)) dp 0"
    let ?new = "dp@[?prev+?v]"
    have WIDTH: "(width::int)=(C::int)+1" using H by (blast 6)
    have JC: "0 \<le> j \<and> j \<le> C" using H by linarith
    have N: "0 \<le> n \<and> n \<le> 300" using H by linarith
    have IN: "i \<le> n" using H by (blast 6)
    have ITEM0: "0 \<le> i-1" using H by linarith
    have PROG: "KnapsackRowProgress weights vals C dp i j" using H by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises HEAP for m
      proof -
        let ?S = "IntArray.seg ?base 0 (i*width+j+1) ?new"
        let ?U = "IntArray.undef_seg ?base (i*width+j+1) ((n+1)*(C+1))"
        let ?V = "IntArray.full vp n vals"
        let ?W = "IntArray.full wp n weights"
        let ?T = "IntArray.undef_seg ?base ((n+1)*(C+1)) 90601"
        let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
        have HM: "m \<in> ?sep (?sep (?sep (?sep ?S ?U) ?V) ?W) ?T"
          using HEAP by simp
        obtain h4 ht where M4: "h4 \<in> ?sep (?sep (?sep ?S ?U) ?V) ?W"
          and MT: "ht \<in> ?T" using sep_view__cell_recurrence[OF HM] by (blast 6)
        obtain h3 hw where M3: "h3 \<in> ?sep (?sep ?S ?U) ?V"
          and MW: "hw \<in> ?W" using sep_view__cell_recurrence[OF M4] by (blast 6)
        obtain h2 hv where M2: "h2 \<in> ?sep ?S ?U"
          and MV: "hv \<in> ?V" using sep_view__cell_recurrence[OF M3] by (blast 6)
        obtain hs hu where MS: "hs \<in> ?S" and MU: "hu \<in> ?U"
          using sep_view__cell_recurrence[OF M2] by (blast 6)
        have WL: "Zlength weights=n"
          using MW IntArray.full_Zlength[of wp n weights]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have VL: "Zlength vals=n"
          using MV IntArray.full_Zlength[of vp n vals]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have DL: "Zlength ?new=i*width+j+1"
          using MS IntArray.seg_Zlength[of ?base 0 "i*width+j+1" ?new]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have D: "Zlength dp=i*(C+1)+j" using DL WIDTH by (simp add: Zlength_def)
        have ITEM: "0 \<le> i-1 \<and> i-1<Zlength weights" using H WL by linarith
        have LEN: "Zlength weights=Zlength vals" using WL VL by simp
        have NN: "\<forall>q. 0 \<le> q \<and> q<Zlength weights \<longrightarrow> 0 \<le> Znth q weights 0"
        proof (intro allI impI)
          fix q assume Q: "0 \<le> q \<and> q<Zlength weights"
          have B: "nat q<length weights" using Q by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat q \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          have "1 \<le> weights ! nat q" using W MEM by (simp add: list_all_iff)
          then show "0 \<le> Znth q weights 0" using B by (simp add: Positional.Znth_def; linarith)
        qed
        have WNN: "0 \<le> ?w" using NN ITEM by (blast 6)
        have WPOS: "1 \<le> ?w"
        proof -
          have B: "nat (i-1)<length weights" using ITEM by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat (i-1) \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          show ?thesis using W MEM B by (simp add: list_all_iff Positional.Znth_def)
        qed
        have IDX: "0 \<le> KnapsackCellIndex C (i-1) j \<and>
          KnapsackCellIndex C (i-1) j<i*(C+1)+j"
          using H WIDTH unfolding KnapsackCellIndex_def by simp
        have OLD: "KnapsackCellCorrect weights vals (i-1) j ?without"
          using KnapsackRowProgress_lookup_cell[OF PROG ITEM0 JC IDX] WIDTH
          by (simp add: KnapsackCellIndex_def)

    have SHIFT: "0 \<le> j-?w \<and> j-?w \<le> C" using H WPOS by linarith
    have IDX2: "0 \<le> KnapsackCellIndex C (i-1) (j-?w) \<and>
      KnapsackCellIndex C (i-1) (j-?w)<i*(C+1)+j"
      using H WIDTH unfolding KnapsackCellIndex_def by simp
    have PREV: "KnapsackCellCorrect weights vals (i-1) (j-?w) ?prev"
      using KnapsackRowProgress_lookup_cell[OF PROG ITEM0 SHIFT IDX2] WIDTH
      by (simp add: KnapsackCellIndex_def)
    have CELL: "KnapsackCellCorrect weights vals i j (?prev+?v)"
      using KnapsackCellCorrect_take_better[OF ITEM LEN refl refl WNN NN OLD PREV] H
      by simp
        have EXT: "KnapsackRowProgress weights vals C ?new i (j+1) \<and>
          list_all (\<lambda>x. 0 \<le> x) ?new \<and> list_all (\<lambda>x. x \<le> 4000000) ?new"
          by (rule knapsack_written_extension__cell_recurrence[OF N VL IN JC D PROG _ _ _ _ CELL])
             (use H in \<open>blast 6\<close>)+
        have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
          by unfold_locales
        have MOVED: "m \<in> ?sep (?sep (?sep (?sep ?W ?V) ?S) ?U) ?T"
          using HM
          by (simp only: sep_reorder__cell_recurrence[OF PR, where A="?S" and B="?U" and C="?V" and D="?W" and E="?T"])
        have SPACE:
          "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
            (DerivedNamesSig.sepcon FunAssertion.SL.join
              (DerivedNamesSig.sepcon FunAssertion.SL.join
                (DerivedNamesSig.sepcon FunAssertion.SL.join
                  (IntArray.full wp n weights) (IntArray.full vp n vals))
                (IntArray.seg ?base 0 (i*width+(j+1)) ?new))
              (IntArray.undef_seg ?base (i*width+(j+1)) ((n+1)*(C+1))))
            (IntArray.undef_seg ?base ((n+1)*(C+1)) 90601)"
          using MOVED
          by (simp only: add.assoc)
        show ?thesis
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          apply (simp only: mem_Collect_eq)
          apply (rule exI[where x="?new"])
          using EXT SPACE H JC
          by (auto; linarith)
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_6_4 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_6_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights vals wp vp n C dp width i j
  proof -
    let ?base = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"
    let ?w = "Znth (i-1) weights 0"
    let ?v = "Znth (i-1) vals 0"
    let ?without = "Znth ((i-1)*width+j) dp 0"
    let ?prev = "Znth ((i-1)*width+(j-?w)) dp 0"
    let ?new = "dp@[?without]"
    have WIDTH: "width=C+1" using H by (blast 6)
    have JC: "0 \<le> j \<and> j \<le> C" using H by linarith
    have N: "0 \<le> n \<and> n \<le> 300" using H by linarith
    have IN: "i \<le> n" using H by (blast 6)
    have ITEM0: "0 \<le> i-1" using H by linarith
    have PROG: "KnapsackRowProgress weights vals C dp i j" using H by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises HEAP for m
      proof -
        let ?S = "IntArray.seg ?base 0 (i*width+j+1) ?new"
        let ?U = "IntArray.undef_seg ?base (i*width+j+1) ((n+1)*(C+1))"
        let ?V = "IntArray.full vp n vals"
        let ?W = "IntArray.full wp n weights"
        let ?T = "IntArray.undef_seg ?base ((n+1)*(C+1)) 90601"
        let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
        have HM: "m \<in> ?sep (?sep (?sep (?sep ?S ?U) ?V) ?W) ?T"
          using HEAP by simp
        obtain h4 ht where M4: "h4 \<in> ?sep (?sep (?sep ?S ?U) ?V) ?W"
          and MT: "ht \<in> ?T" using sep_view__cell_recurrence[OF HM] by (blast 6)
        obtain h3 hw where M3: "h3 \<in> ?sep (?sep ?S ?U) ?V"
          and MW: "hw \<in> ?W" using sep_view__cell_recurrence[OF M4] by (blast 6)
        obtain h2 hv where M2: "h2 \<in> ?sep ?S ?U"
          and MV: "hv \<in> ?V" using sep_view__cell_recurrence[OF M3] by (blast 6)
        obtain hs hu where MS: "hs \<in> ?S" and MU: "hu \<in> ?U"
          using sep_view__cell_recurrence[OF M2] by (blast 6)
        have WL: "Zlength weights=n"
          using MW IntArray.full_Zlength[of wp n weights]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have VL: "Zlength vals=n"
          using MV IntArray.full_Zlength[of vp n vals]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have DL: "Zlength ?new=i*width+j+1"
          using MS IntArray.seg_Zlength[of ?base 0 "i*width+j+1" ?new]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have D: "Zlength dp=i*(C+1)+j" using DL WIDTH by (simp add: Zlength_def)
        have ITEM: "0 \<le> i-1 \<and> i-1<Zlength weights" using H WL by linarith
        have LEN: "Zlength weights=Zlength vals" using WL VL by simp
        have NN: "\<forall>q. 0 \<le> q \<and> q<Zlength weights \<longrightarrow> 0 \<le> Znth q weights 0"
        proof (intro allI impI)
          fix q assume Q: "0 \<le> q \<and> q<Zlength weights"
          have B: "nat q<length weights" using Q by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat q \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          have "1 \<le> weights ! nat q" using W MEM by (simp add: list_all_iff)
          then show "0 \<le> Znth q weights 0" using B by (simp add: Positional.Znth_def; linarith)
        qed
        have WNN: "0 \<le> ?w" using NN ITEM by (blast 6)
        have WPOS: "1 \<le> ?w"
        proof -
          have B: "nat (i-1)<length weights" using ITEM by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat (i-1) \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          show ?thesis using W MEM B by (simp add: list_all_iff Positional.Znth_def)
        qed
        have IDX: "0 \<le> KnapsackCellIndex C (i-1) j \<and>
          KnapsackCellIndex C (i-1) j<i*(C+1)+j"
          using H WIDTH unfolding KnapsackCellIndex_def by simp
        have OLD: "KnapsackCellCorrect weights vals (i-1) j ?without"
          using KnapsackRowProgress_lookup_cell[OF PROG ITEM0 JC IDX] WIDTH
          by (simp add: KnapsackCellIndex_def)

    have SHIFT: "0 \<le> j-?w \<and> j-?w \<le> C" using H WPOS by linarith
    have IDX2: "0 \<le> KnapsackCellIndex C (i-1) (j-?w) \<and>
      KnapsackCellIndex C (i-1) (j-?w)<i*(C+1)+j"
      using H WIDTH unfolding KnapsackCellIndex_def by simp
    have PREV: "KnapsackCellCorrect weights vals (i-1) (j-?w) ?prev"
      using KnapsackRowProgress_lookup_cell[OF PROG ITEM0 SHIFT IDX2] WIDTH
      by (simp add: KnapsackCellIndex_def)
    have CELL: "KnapsackCellCorrect weights vals i j (?without)"
      using KnapsackCellCorrect_keep_without_when_better_or_equal[OF ITEM LEN refl refl WNN NN OLD PREV] H
      by simp
        have EXT: "KnapsackRowProgress weights vals C ?new i (j+1) \<and>
          list_all (\<lambda>x. 0 \<le> x) ?new \<and> list_all (\<lambda>x. x \<le> 4000000) ?new"
          by (rule knapsack_written_extension__cell_recurrence[OF N VL IN JC D PROG _ _ _ _ CELL])
             (use H in \<open>blast 6\<close>)+
        have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
          by unfold_locales
        have MOVED: "m \<in> ?sep (?sep (?sep (?sep ?W ?V) ?S) ?U) ?T"
          using HM
          by (simp only: sep_reorder__cell_recurrence[OF PR, where A="?S" and B="?U" and C="?V" and D="?W" and E="?T"])
        have SPACE:
          "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
            (DerivedNamesSig.sepcon FunAssertion.SL.join
              (DerivedNamesSig.sepcon FunAssertion.SL.join
                (DerivedNamesSig.sepcon FunAssertion.SL.join
                  (IntArray.full wp n weights) (IntArray.full vp n vals))
                (IntArray.seg ?base 0 (i*width+(j+1)) ?new))
              (IntArray.undef_seg ?base (i*width+(j+1)) ((n+1)*(C+1))))
            (IntArray.undef_seg ?base ((n+1)*(C+1)) 90601)"
          using MOVED
          by (simp only: add.assoc)
        show ?thesis
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          apply (simp only: mem_Collect_eq)
          apply (rule exI[where x="?new"])
          using EXT SPACE H JC
          by (auto; linarith)
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_6_5 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_6_5"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights vals wp vp n C dp width i j
  proof -
    let ?base = "cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp''"
    let ?w = "Znth (i-1) weights 0"
    let ?v = "Znth (i-1) vals 0"
    let ?without = "Znth ((i-1)*width+j) dp 0"
    let ?prev = "Znth ((i-1)*width+(j-?w)) dp 0"
    let ?new = "dp@[?without]"
    have WIDTH: "width=C+1" using H by (blast 6)
    have JC: "0 \<le> j \<and> j \<le> C" using H by linarith
    have N: "0 \<le> n \<and> n \<le> 300" using H by linarith
    have IN: "i \<le> n" using H by (blast 6)
    have ITEM0: "0 \<le> i-1" using H by linarith
    have PROG: "KnapsackRowProgress weights vals C dp i j" using H by (blast 6)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises HEAP for m
      proof -
        let ?S = "IntArray.seg ?base 0 (i*width+j+1) ?new"
        let ?U = "IntArray.undef_seg ?base (i*width+j+1) ((n+1)*(C+1))"
        let ?V = "IntArray.full vp n vals"
        let ?W = "IntArray.full wp n weights"
        let ?T = "IntArray.undef_seg ?base ((n+1)*(C+1)) 90601"
        let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
        have HM: "m \<in> ?sep (?sep (?sep (?sep ?S ?U) ?V) ?W) ?T"
          using HEAP by simp
        obtain h4 ht where M4: "h4 \<in> ?sep (?sep (?sep ?S ?U) ?V) ?W"
          and MT: "ht \<in> ?T" using sep_view__cell_recurrence[OF HM] by (blast 6)
        obtain h3 hw where M3: "h3 \<in> ?sep (?sep ?S ?U) ?V"
          and MW: "hw \<in> ?W" using sep_view__cell_recurrence[OF M4] by (blast 6)
        obtain h2 hv where M2: "h2 \<in> ?sep ?S ?U"
          and MV: "hv \<in> ?V" using sep_view__cell_recurrence[OF M3] by (blast 6)
        obtain hs hu where MS: "hs \<in> ?S" and MU: "hu \<in> ?U"
          using sep_view__cell_recurrence[OF M2] by (blast 6)
        have WL: "Zlength weights=n"
          using MW IntArray.full_Zlength[of wp n weights]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have VL: "Zlength vals=n"
          using MV IntArray.full_Zlength[of vp n vals]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have DL: "Zlength ?new=i*width+j+1"
          using MS IntArray.seg_Zlength[of ?base 0 "i*width+j+1" ?new]
          unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
        have D: "Zlength dp=i*(C+1)+j" using DL WIDTH by (simp add: Zlength_def)
        have ITEM: "0 \<le> i-1 \<and> i-1<Zlength weights" using H WL by linarith
        have LEN: "Zlength weights=Zlength vals" using WL VL by simp
        have NN: "\<forall>q. 0 \<le> q \<and> q<Zlength weights \<longrightarrow> 0 \<le> Znth q weights 0"
        proof (intro allI impI)
          fix q assume Q: "0 \<le> q \<and> q<Zlength weights"
          have B: "nat q<length weights" using Q by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat q \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          have "1 \<le> weights ! nat q" using W MEM by (simp add: list_all_iff)
          then show "0 \<le> Znth q weights 0" using B by (simp add: Positional.Znth_def; linarith)
        qed
        have WNN: "0 \<le> ?w" using NN ITEM by (blast 6)
        have WPOS: "1 \<le> ?w"
        proof -
          have B: "nat (i-1)<length weights" using ITEM by (simp add: Zlength_def; linarith)
          have MEM: "weights ! nat (i-1) \<in> set weights" by (rule nth_mem[OF B])
          have W: "list_all (\<lambda>x. 1 \<le> x) weights" using H by (blast 6)
          show ?thesis using W MEM B by (simp add: list_all_iff Positional.Znth_def)
        qed
        have IDX: "0 \<le> KnapsackCellIndex C (i-1) j \<and>
          KnapsackCellIndex C (i-1) j<i*(C+1)+j"
          using H WIDTH unfolding KnapsackCellIndex_def by simp
        have OLD: "KnapsackCellCorrect weights vals (i-1) j ?without"
          using KnapsackRowProgress_lookup_cell[OF PROG ITEM0 JC IDX] WIDTH
          by (simp add: KnapsackCellIndex_def)

    have CELL: "KnapsackCellCorrect weights vals i j ?without"
      using KnapsackCellCorrect_too_heavy[OF ITEM LEN refl refl _ NN OLD] H
      by simp
        have EXT: "KnapsackRowProgress weights vals C ?new i (j+1) \<and>
          list_all (\<lambda>x. 0 \<le> x) ?new \<and> list_all (\<lambda>x. x \<le> 4000000) ?new"
          by (rule knapsack_written_extension__cell_recurrence[OF N VL IN JC D PROG _ _ _ _ CELL])
             (use H in \<open>blast 6\<close>)+
        have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
          by unfold_locales
        have MOVED: "m \<in> ?sep (?sep (?sep (?sep ?W ?V) ?S) ?U) ?T"
          using HM
          by (simp only: sep_reorder__cell_recurrence[OF PR, where A="?S" and B="?U" and C="?V" and D="?W" and E="?T"])
        have SPACE:
          "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
            (DerivedNamesSig.sepcon FunAssertion.SL.join
              (DerivedNamesSig.sepcon FunAssertion.SL.join
                (DerivedNamesSig.sepcon FunAssertion.SL.join
                  (IntArray.full wp n weights) (IntArray.full vp n vals))
                (IntArray.seg ?base 0 (i*width+(j+1)) ?new))
              (IntArray.undef_seg ?base (i*width+(j+1)) ((n+1)*(C+1))))
            (IntArray.undef_seg ?base ((n+1)*(C+1)) 90601)"
          using MOVED
          by (simp only: add.assoc)
        show ?thesis
          unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          apply (simp only: mem_Collect_eq)
          apply (rule exI[where x="?new"])
          using EXT SPACE H JC
          by (auto; linarith)
      qed
      done
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_7 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_7"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights vals weights_ptr vals_ptr n cap dp width i j
  proof -
    have j: "j=cap+1" using H by linarith
    have rows: "KnapsackRowsDone weights vals cap dp (i+1)"
      by (rule KnapsackRowProgress_end_to_RowsDone[OF j H(16)])
    have index: "i*width+j=(i+1)*width" using H(2) j by (simp add: algebra_simps)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=dp])
      using H rows index by auto
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_8 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_8"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for weights vals weights_ptr vals_ptr n cap dp width i
  proof -
    have i: "i=n+1" using H by linarith
    have low: "0 \<le> n*width+cap"
      using H by (simp add: H(2); intro add_nonneg_nonneg mult_nonneg_nonneg; linarith)
    have high: "n*width+cap < (n+1)*(cap+1)"
      using H(2) by (simp add: algebra_simps)
    have rows: "KnapsackRowsDone weights vals cap dp (n+1)" using H(14) i by simp
    have cell: "KnapsackCellCorrect weights vals n cap (Znth (n*width+cap) dp 0)"
      using KnapsackRowsDone_lookup_cell[OF rows H(3), where lookup_col=cap]
        H(2,5) low high unfolding KnapsackCellIndex_def by auto
    have optimal: "KnapsackMaxValue weights vals n cap (Znth (n*width+cap) dp 0)"
      using cell unfolding KnapsackCellCorrect_def .
    have index: "i*width=(n+1)*(cap+1)" using i H(2) by simp
    have empty: "IntArray.undef_seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') ((n+1)*(cap+1)) ((n+1)*(cap+1)) =
        DerivedNamesSig.emp FunAssertion.SL.is_unit"
      using IntArray.undef_seg_empty[of "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'')" "(n+1)*(cap+1)"]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def by (blast 6)
    have full: "IntArray.seg (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') 0 ((n+1)*(cap+1)) dp =
        IntArray.full (cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''dp'') ((n+1)*(cap+1)) dp"
      unfolding ArrayLib_Operations_Internal.seg_def ArrayLib_Operations_Internal.full_def
        SimpleC_Store_Operations.store_array_def by simp
    have primitive: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
      by unfold_locales
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=dp])
      using H optimal low high
      by (simp add: i empty full sep_emp__control_and_bounds[OF primitive])
  qed
  done

lemma proof_of_zeroOneKnapsack_entail_wit_9 [zero_one_knapsack_goal_vc_proofs]: "vc.zeroOneKnapsack_entail_wit_9"
  apply (rule disjI2)
  using proof_of_zeroOneKnapsack_entail_wit_9_split_goal_spatial
  apply assumption
  done

end

end


