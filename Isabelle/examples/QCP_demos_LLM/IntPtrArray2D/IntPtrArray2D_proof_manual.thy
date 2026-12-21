theory IntPtrArray2D_proof_manual
  imports IntPtrArray2D_goal IntPtrArray2D_proof_auto "Strategy_int_ptr_array2.int_ptr_array2_strategy_proof"

  IntPtrArray2D_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntPtrArray2D_goal.IntPtrArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma selected_size_ptr:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_ptr = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_max_fill_safety_wit_7_split_goal_1: "vc.max_fill_safety_wit_7_split_goal_1"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap rowptr j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using B H(7) H(12) H(23) H(1) by (auto; linarith)
  qed
  done

lemma proof_of_max_fill_safety_wit_7_split_goal_2: "vc.max_fill_safety_wit_7_split_goal_2"
  unfolding selected_size_ptr
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap rowptr j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using B H(7) H(12) H(23) H(1) by (auto; linarith)
  qed
  done

lemma proof_of_max_fill_safety_wit_9_split_goal_1: "vc.max_fill_safety_wit_9_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have I: "i \<le> 100" using H(3,9) by linarith
  have M: "i * cols \<le> 100 * cols" by (rule mult_right_mono[OF I H(4)])
  have B: "out + (zquot (s - 1) cap + 1) \<le> INT_MAX" using H(1-13) Q M by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_9_split_goal_2: "vc.max_fill_safety_wit_9_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "INT_MIN \<le> out + (zquot (s - 1) cap + 1)" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_10_split_goal_1: "vc.max_fill_safety_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "zquot (s - 1) cap + 1 \<le> INT_MAX" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_max_fill_safety_wit_10_split_goal_2: "vc.max_fill_safety_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  have B: "INT_MIN \<le> zquot (s - 1) cap + 1" using H(1-13) Q by linarith
  show ?thesis using B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_1_split_goal_1: "vc.max_fill_entail_wit_1_split_goal_1"
  by blast
*)

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_1_split_goal_2: "vc.max_fill_entail_wit_1_split_goal_2"
  by blast
*)

lemma proof_of_max_fill_entail_wit_2_split_goal_1: "vc.max_fill_entail_wit_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for rows grid n cols capacity i out ptr d m
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    have L: "Zlength (Znth i rows d)=cols" using H(11) H(1,2) by (blast 6)
    show ?thesis using L D by simp
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_2_split_goal_2: "vc.max_fill_entail_wit_2_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_2_split_goal_3: "vc.max_fill_entail_wit_2_split_goal_3"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

lemma proof_of_max_fill_entail_wit_2_split_goal_spatial: "vc.max_fill_entail_wit_2_split_goal_spatial"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for rows grid n cols capacity i out ptr d m
  proof -
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF H(2)]) (use H(1) H(10) in simp)
    show ?thesis using H(15) by (simp only: D common_sep_comm)
  qed
  done

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_3_split_goal_1: "vc.max_fill_entail_wit_3_split_goal_1"
  by blast
*)

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_3_split_goal_2: "vc.max_fill_entail_wit_3_split_goal_2"
  by blast
*)

lemma proof_of_max_fill_entail_wit_4_split_goal_1: "vc.max_fill_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_2: "vc.max_fill_entail_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_3: "vc.max_fill_entail_wit_4_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

lemma proof_of_max_fill_entail_wit_4_split_goal_4: "vc.max_fill_entail_wit_4_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    have B: "0 \<le> Znth j (Znth i rows []) 0 \<and> Znth j (Znth i rows []) 0 \<le> 1"
      by (rule cell_value_bounds__pointer_grid[OF H(16) H(10) H(11) H(2) H(1) H(18)])
    show ?thesis
      using B H(12) H(23) H(1) by linarith
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_5_split_goal_1: "vc.max_fill_entail_wit_5_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_5_split_goal_2: "vc.max_fill_entail_wit_5_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (intro allI impI; simp only: mem_Collect_eq; blast)
*)

lemma proof_of_max_fill_entail_wit_5_split_goal_spatial: "vc.max_fill_entail_wit_5_split_goal_spatial"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding selected_size_ptr DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for rows grid n cols capacity ptr j i total out d m
  proof -
    note M = rules.IntPtrArray2.missing_i_merge_to_full[of i n grid ptr "Znth i rows []" rows, OF H(10,11)]
    show ?thesis
      using M rotate_sep__pointer_grid[OF PR] H(26)
      unfolding DerivedNamesSig.derivable1_def
      by (fastforce simp: replace_Znth_Znth StorePtrAsElement_Internal.cell_def StorePtrAsElement_Internal.sizeA_def
        DerivedPred_Operations_Internal.poly_store_def
        CArch.Arch32.ptr_size_def
        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done
qed

lemma proof_of_max_fill_entail_wit_6_1_split_goal_1: "vc.max_fill_entail_wit_6_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  show ?thesis using H(1-13) Q by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_max_fill_entail_wit_6_1_split_goal_2: "vc.max_fill_entail_wit_6_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  have Q: "0 \<le> zquot (s - 1) cap \<and> zquot (s - 1) cap + 1 \<le> s"
    by (rule quotient_bounds__pointer_grid[OF H(1) H(6)])
  show ?thesis using H(1-13) Q by (simp add: algebra_simps; linarith)
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_6_1_split_goal_3: "vc.max_fill_entail_wit_6_1_split_goal_3"
  by blast
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_6_1_split_goal_4: "vc.max_fill_entail_wit_6_1_split_goal_4"
  by blast
*)

lemma proof_of_max_fill_entail_wit_6_2_split_goal_1: "vc.max_fill_entail_wit_6_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows n cols cap i s out d
  proof -
  show ?thesis using H(1-13)  by (simp add: algebra_simps; linarith)
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_6_2_split_goal_2: "vc.max_fill_entail_wit_6_2_split_goal_2"
  by blast
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_max_fill_entail_wit_6_2_split_goal_3: "vc.max_fill_entail_wit_6_2_split_goal_3"
  by blast
*)

lemma proof_of_max_fill_safety_wit_7 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_7"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap ptr j i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_7_split_goal_1[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = proof_of_max_fill_safety_wit_7_split_goal_2[unfolded selected_size_ptr, THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=ptr], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_safety_wit_9 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_9"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_9_split_goal_1[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_safety_wit_9_split_goal_2[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_safety_wit_10 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_safety_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_safety_wit_10_split_goal_1[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    note S2 = proof_of_max_fill_safety_wit_10_split_goal_2[THEN spec[where x=rows], THEN spec[where x=grid], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap d
  proof -
    note S1 = proof_of_max_fill_entail_wit_1_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)]]
    note S2 = proof_of_max_fill_entail_wit_1_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
*)

lemma proof_of_max_fill_entail_wit_2 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_2"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8
  proof -
    note S0 = proof_of_max_fill_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
      THEN spec[where x=arg7],
      THEN spec[where x=arg8],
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
    note S1 = proof_of_max_fill_entail_wit_2_split_goal_spatial[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
      THEN spec[where x=arg7],
      THEN spec[where x=arg8],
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
    show ?thesis by (rule qcp_and_split[OF S0 S1])
  qed
  done

(* migrated from manual registration
lemma proof_of_max_fill_entail_wit_3 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_3_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    note S2 = proof_of_max_fill_entail_wit_3_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)]]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done
*)

lemma proof_of_max_fill_entail_wit_4 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_4"
  unfolding selected_size_ptr
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows nr nc cap j i s out d
  proof -
    note S1 = proof_of_max_fill_entail_wit_4_split_goal_1[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S2 = proof_of_max_fill_entail_wit_4_split_goal_2[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S3 = proof_of_max_fill_entail_wit_4_split_goal_3[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    note S4 = proof_of_max_fill_entail_wit_4_split_goal_4[THEN spec[where x=rows], THEN spec[where x=nr], THEN spec[where x=nc], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d], THEN mp[OF _ H(1)], THEN mp[OF _ H(2)], THEN mp[OF _ H(3)], THEN mp[OF _ H(4)], THEN mp[OF _ H(5)], THEN mp[OF _ H(6)], THEN mp[OF _ H(7)], THEN mp[OF _ H(8)], THEN mp[OF _ H(9)], THEN mp[OF _ H(10)], THEN mp[OF _ H(11)], THEN mp[OF _ H(12)], THEN mp[OF _ H(13)], THEN mp[OF _ H(14)], THEN mp[OF _ H(15)], THEN mp[OF _ H(16)], THEN mp[OF _ H(17)], THEN mp[OF _ H(18)], THEN mp[OF _ H(19)], THEN mp[OF _ H(20)], THEN mp[OF _ H(21)], THEN mp[OF _ H(22)], THEN mp[OF _ H(23)], THEN mp[OF _ H(24)], THEN mp[OF _ H(25)]]
    show ?thesis using S1 S2 S3 S4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_5 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_5"
  unfolding selected_size_ptr
  by (rule disjI2, rule proof_of_max_fill_entail_wit_5_split_goal_spatial[unfolded selected_size_ptr])

lemma proof_of_max_fill_entail_wit_6_1 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_6_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  proof -
    note S0 = proof_of_max_fill_entail_wit_6_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
      THEN spec[where x=arg7],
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
      THEN mp[OF _ H(15)],
      THEN mp[OF _ H(16)]]
    note S1 = proof_of_max_fill_entail_wit_6_1_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
      THEN spec[where x=arg7],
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
      THEN mp[OF _ H(15)],
      THEN mp[OF _ H(16)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_max_fill_entail_wit_6_2 [IntPtrArray2D_goal_vc_proofs]: "vc.max_fill_entail_wit_6_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  proof -
    note S0 = proof_of_max_fill_entail_wit_6_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
      THEN spec[where x=arg7],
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
      THEN mp[OF _ H(15)],
      THEN mp[OF _ H(16)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

end

end
