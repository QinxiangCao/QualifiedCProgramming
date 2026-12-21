theory int_ptr_array2_strategy_proof
  imports int_ptr_array2_strategy_goal

  int_ptr_array2_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: int_ptr_array2_strategy_goal.int_ptr_array2_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_int_ptr_array2_strategy1 [int_ptr_array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.int_ptr_array2_strategy1"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding scalar_sizes_for_arch
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      emp_left__ptr_rows[OF PR]
    apply (intro allI impI)
    subgoal premises H for i n p rows d w
  proof -
    note S = rules.IntPtrArray2.full_split_to_missing_i[of i n p rows]
    note L = rules.IntPtrArray2.full_Zlength[of p n rows]
    have B: "0 \<le> i" "i < n" using H by (auto split: if_splits)
    have LEN: "Zlength rows=n"
      using L H B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have D: "Znth i rows d = Znth i rows []"
      by (rule Znth_indep[OF B(1)]) (use B(2) LEN in simp)
    note HP = H[unfolded mem_Collect_eq, THEN conjunct2]
    note X = S[OF B, unfolded DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def mem_Collect_eq, rule_format, OF HP]
    note RR = read_ramify__ptr_rows[OF PR]
    show ?thesis
      using X
      apply (simp only: DerivedNamesSig.exp_def mem_Collect_eq)
      apply (elim exE)
      subgoal premises W for r
    proof -
      show ?thesis
        apply (rule exI[where x=r])
        apply (simp add: DerivedNamesSig.emp_def)
        apply (rule RR)
        using W
        by (simp add: D StorePtrAsElement_Internal.sizeA_def
          DerivedPred_Operations_Internal.poly_store_def
          Arch32.ptr_size_def
          DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
    qed
    done
  qed
  done
qed

lemma proof_of_int_ptr_array2_strategy4 [int_ptr_array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.int_ptr_array2_strategy4"
  proof -
  have E: "\<And>P. DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
  proof (rule set_eqI)
    fix P x
    show "x \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> x \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using FunAssertion.SL.unit_join[rule_format, of x]
      by (auto dest: FunAssertion.SL.join_comm
          FunAssertion.SL.unit_spec)
  qed
  show ?thesis
    unfolding DerivedNamesSig.truep_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.allp_def
      DerivedNamesSig.derivable1_def
    by (simp only: UNIV_I simp_thms Collect_mem_eq E;
        auto simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def
          dest: FunAssertion.SL.unit_spec)
qed

(* This regenerated strategy set no longer has int_ptr_array2_strategy5.
lemma proof_of_int_ptr_array2_strategy5 [int_ptr_array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.int_ptr_array2_strategy5"
  proof -
  have E: "\<And>P. DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) P = P"
  proof (rule set_eqI)
    fix P x
    show "x \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.emp FunAssertion.SL.is_unit) P \<longleftrightarrow> x \<in> P"
      unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using FunAssertion.SL.unit_join[rule_format, of x]
      by (auto dest: FunAssertion.SL.join_comm
          FunAssertion.SL.unit_spec)
  qed
  show ?thesis
    unfolding DerivedNamesSig.truep_def DerivedNamesSig.andp_def
      DerivedNamesSig.derivable1_def
    by (simp only: UNIV_I simp_thms Collect_mem_eq E;
        auto simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def
          dest: FunAssertion.SL.unit_spec)
qed
*)

(* This regenerated strategy set no longer has int_ptr_array2_strategy2.
lemma proof_of_int_ptr_array2_strategy2 [int_ptr_array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.int_ptr_array2_strategy2"
  proof -
  have PR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      emp_left__ptr_rows[OF PR]
    apply (intro allI impI)
    subgoal premises H for i n rows r p d w
  proof -
    have B: "0 \<le> i" "i < n" using H by (auto split: if_splits)
    note M = rules.IntPtrArray2.missing_i_merge_to_full[of i n p r "Znth i rows d" rows, OF B]
    note SW = sep_swap__ptr_rows[OF PR]
    note FW = frame_unit_wand__ptr_rows[OF PR]
    show ?thesis using H B M
      unfolding DerivedNamesSig.derivable1_def
      by (fastforce intro: FW simp: SW replace_Znth_Znth
        DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        StorePtrAsElement_Internal.storeA_def DerivedPred_Operations_Internal.poly_store_def

        DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def)
  qed
  done
qed
*)

end

end
