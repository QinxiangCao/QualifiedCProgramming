theory P012_1326A_bad_ugly_numbers_proof_manual
  imports P012_1326A_bad_ugly_numbers_goal P012_1326A_bad_ugly_numbers_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P012_1326A_bad_ugly_numbers_goal.P012_1326A_bad_ugly_numbers_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for n chars i k
  proof (cases "k = i")
    case True
    have pos: "k = Zlength chars" using True H(6) by simp
    show ?thesis unfolding pos by (simp add: Positional.Znth_def nth_append)
  next
    case False
    have b: "1 \<le> k \<and> k < i" using H(9) False by linarith
    have prev: "Znth k chars 0 = 51" by (rule H(8)[THEN spec, THEN mp, OF b])
    have keep: "Znth k (chars @ [51]) 0 = Znth k chars 0"
      by (rule app_Znth1; use H(6) b in linarith)
    show ?thesis using keep prev by simp
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for n chars i
  proof -
    have nonempty: "chars \<noteq> []" using H(4,6) by auto
    show ?thesis using H(7) nonempty
      by (cases chars) (simp_all add: Positional.Znth_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_3: "vc.solver_entail_wit_2_split_goal_3"
  by (simp add: Positional.Zlength_def)

lemma proof_of_solver_entail_wit_1 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_entail_wit_1"
  unfolding selected_size_char
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for n out
  proof -
    have B: "2 \<le> n" using H by linarith
    have C: "\<forall>m. m \<in> store_char out 50 \<longrightarrow>
        m \<in> CharArray.seg out 0 1 [50]"
      using rules.CharArray.seg_single[of out 0 50]
      unfolding DerivedNamesSig.derivable1_def StoreCharAsElement_Internal.cell_def StoreCharAsElement_Internal.sizeA_def by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="[50::int]"])
      using B H C
      by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.sepcon_def Positional.Zlength_def Positional.Znth_def)
  qed
  done

lemma proof_of_solver_entail_wit_2 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for n chars i
  proof -
    have A: "Znth 0 (chars @ [51]) 0 = 50"
      using proof_of_solver_entail_wit_2_split_goal_2
        [rule_format (no_asm), OF H] .
    have B: "Zlength (chars @ [51]) = i+1"
      using proof_of_solver_entail_wit_2_split_goal_3
        [rule_format (no_asm), OF H] .
    have C: "\<forall>k. 1 \<le> k \<and> k < i + 1 \<longrightarrow> Znth k (chars @ [51]) 0 = 51"
      by (intro allI impI; rule proof_of_solver_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]; assumption)
    show ?thesis using A B C
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for n out chars i
  proof -
    let ?digits = "map (\<lambda>c::int. c - 48) chars"
    have idx: "i = n" using h(1,5) by linarith
    have len: "Zlength chars = n" using h(6) idx by simp
    have dlen: "Zlength ?digits = n"
      using Zlength_map_Z__spec_results[where f="\<lambda>c::int. c - 48" and l=chars] len by simp
    have zero: "0 \<le> (0::int) \<and> 0 < Zlength chars" using h(2) len by linarith
    have first: "Znth 0 ?digits 0 = 2"
      using Znth_map_inbounds_Z__spec_results[OF zero, where f="\<lambda>c::int. c - 48" and da=0 and db=0] h(7) by simp
    have rest: "\<forall>k. 1 \<le> k \<and> k < n \<longrightarrow> Znth k ?digits 0 = 3"
    proof (intro allI impI)
      fix k assume bound: "1 \<le> k \<and> k < n"
      have kb: "0 \<le> k \<and> k < Zlength chars" using bound len by linarith
      have ki: "1 \<le> k \<and> k < i" using bound idx by simp
      have kc: "Znth k chars 0 = 51" using h(8) ki by (blast 6)
      show "Znth k ?digits 0 = 3"
        using Znth_map_inbounds_Z__spec_results[OF kb, where f="\<lambda>c::int. c - 48" and da=0 and db=0] kc by simp
    qed
    have bad: "BadUglyDigits n ?digits"
      by (rule two_then_threes_bad_ugly__spec_results[OF h(2) dlen first rest])
    have spec: "Spec n (Some ?digits)" using bad unfolding Spec_def by (blast 6)
    have ascii: "\<forall>k. 0 \<le> k \<and> k < Zlength ?digits \<longrightarrow> Znth k chars 0 = Znth k ?digits 0 + 48"
    proof (intro allI impI)
      fix k assume bound: "0 \<le> k \<and> k < Zlength ?digits"
      have kb: "0 \<le> k \<and> k < Zlength chars" using bound dlen len by simp
      show "Znth k chars 0 = Znth k ?digits 0 + 48"
        using Znth_map_inbounds_Z__spec_results[OF kb, where f="\<lambda>c::int. c - 48" and da=0 and db=0] by simp
    qed
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x="?digits"])
      apply (rule exI[where x=chars])
      using spec len dlen ascii h(6)
      by (simp add: ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def SimpleC_Store_Operations.store_array_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P012_1326A_bad_ugly_numbers_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (intro allI impI)
  subgoal premises h for n out
  proof -
    have spec: "Spec n None"
      using h(1) no_bad_ugly_length_one__spec_results
      unfolding Spec_def by auto
    show ?thesis
      using spec
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

end

end
