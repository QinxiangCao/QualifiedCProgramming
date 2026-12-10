theory array3_strategy_proof
  imports array3_strategy_goal

  array3_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: array3_strategy_goal.array3_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_array3_strategy1 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy1"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for sak sk si sn sm sam sp scubes d h
proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  interpret S: PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit by (rule SR)
  have B: "0 \<le> si" "si < sn" "sam=sm" "sak=sk"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have P: "h \<in> rules.IntArray3.full sp sn sm sk scubes"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def
    by (simp add: emp_left__plane_rules[OF SR])
  have L: "Zlength scubes = sn"
    using rules.IntArray3.full_Zlength[where x=sp and n=sn and m=sm and k=sk and planes=scubes] P
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have E: "Znth si scubes d = Znth si scubes []"
    using B L by (intro Znth_indep; argo)
  have A: "rules.IntArray3.plane_addr sp sm sk si = sp+si*((4*sak)*sam)"
    using B by (simp add: Array3Lib_Operations_Internal.plane_addr_def StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_front_end_type_def algebra_simps)
  have SP: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (rules.IntArray2.full (sp+si*((4*sak)*sam)) sm sk (Znth si scubes d))
      (rules.IntArray3.missing_i sp si 0 sn sm sk scubes)"
    using rules.IntArray3.full_split_to_missing_i[where x=sp and m=sm and k=sk and planes=scubes, OF B(1,2)] P
    unfolding DerivedNamesSig.derivable1_def A E by blast
  note R = split_wand__plane_rules[where
    N="rules.IntArray2.full (sp+si*((4*sak)*sam)) sm sk"
    and v="Znth si scubes d",
    OF SR SP]
  show ?thesis using R
    by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__plane_rules[OF SR] c_layout_operations_Internal.sizeof_front_end_type_def)
qed
  done

lemma proof_of_array3_strategy2 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy2"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for sak2 sk sam sm sn si sj sl sak sp scubes d h
proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  interpret S: PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit by (rule SR)
  have B: "0 \<le> si" "si < sn" "sam=sm" "sak=sk"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have P: "h \<in> rules.IntArray3.full sp sn sm sk scubes"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def
    by (simp add: emp_left__plane_rules[OF SR])
  have L: "Zlength scubes = sn"
    using rules.IntArray3.full_Zlength[where x=sp and n=sn and m=sm and k=sk and planes=scubes] P
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have E: "Znth si scubes d = Znth si scubes []"
    using B L by (intro Znth_indep; argo)
  have A: "rules.IntArray3.plane_addr sp sm sk si = sp+si*((4*sak)*sam)"
    using B by (simp add: Array3Lib_Operations_Internal.plane_addr_def StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_front_end_type_def algebra_simps)
  have SP: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (rules.IntArray2.full (sp+si*((4*sak)*sam)) sm sk (Znth si scubes d))
      (rules.IntArray3.missing_i sp si 0 sn sm sk scubes)"
    using rules.IntArray3.full_split_to_missing_i[where x=sp and m=sm and k=sk and planes=scubes, OF B(1,2)] P
    unfolding DerivedNamesSig.derivable1_def A E by blast
  show ?thesis
    apply (simp add: emp_left__plane_rules[OF SR] DerivedNamesSig.andp_def DerivedNamesSig.truep_def c_layout_operations_Internal.sizeof_front_end_type_def)
    by (rule split_identity__plane_rules[OF SR SP])
qed
  done

lemma proof_of_array3_strategy6 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy6"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for sak2 sk sam sm sn si sak sp scubes d h
proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  interpret S: PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit by (rule SR)
  have B: "0 \<le> si" "si < sn" "sam=sm" "sak=sk"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have P: "h \<in> rules.IntArray3.full sp sn sm sk scubes"
    using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.truep_def
    by (simp add: emp_left__plane_rules[OF SR])
  have L: "Zlength scubes = sn"
    using rules.IntArray3.full_Zlength[where x=sp and n=sn and m=sm and k=sk and planes=scubes] P
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
  have E: "Znth si scubes d = Znth si scubes []"
    using B L by (intro Znth_indep; argo)
  have A: "rules.IntArray3.plane_addr sp sm sk si = sp+si*((4*sak)*sam)"
    using B by (simp add: Array3Lib_Operations_Internal.plane_addr_def StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_front_end_type_def algebra_simps)
  have SP: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (rules.IntArray2.full (sp+si*((4*sak)*sam)) sm sk (Znth si scubes d))
      (rules.IntArray3.missing_i sp si 0 sn sm sk scubes)"
    using rules.IntArray3.full_split_to_missing_i[where x=sp and m=sm and k=sk and planes=scubes, OF B(1,2)] P
    unfolding DerivedNamesSig.derivable1_def A E by blast
  note R = split_wand__plane_rules[where
    N="rules.IntArray2.full (sp+si*((4*sak)*sam)) sm sk"
    and v="Znth si scubes d",
    OF SR SP]
  show ?thesis using R
    by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def emp_left__plane_rules[OF SR] c_layout_operations_Internal.sizeof_front_end_type_def)
qed
  done

lemma proof_of_array3_strategy4 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy4"
  proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
  apply (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
    emp_left__plane_rules[OF SR])
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def
    DerivedNamesSig.wand_def DerivedNamesSig.coq_prop_def DerivedNamesSig.emp_def
  by (fastforce dest: FunAssertion.SL.unit_spec)

qed

lemma proof_of_array3_strategy5 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy5"
  proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
  apply (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
    emp_left__plane_rules[OF SR])
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.wand_def
    DerivedNamesSig.emp_def
  by (fastforce dest: FunAssertion.SL.unit_spec)

qed

lemma proof_of_array3_strategy3 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy3"
  apply (intro allI)
  subgoal for sak sk si sn sm sam sp scubes d
  proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  note M = rules.IntArray3.missing_i_merge_to_full[
    where x=sp and m=sm and k=sk and i=si and n=sn
      and planes=scubes and plane="Znth si scubes d"]
  show ?thesis
    using M
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    apply (auto simp: emp_left__plane_rules[OF SR] swap_resources__plane_rules
        Array3Lib_Operations_Internal.plane_addr_def StoreIntAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_front_end_type_def replace_Znth_Znth algebra_simps)
    apply (rule subsetD[OF frame_emp_wand__plane_rules])
    by blast
  qed
  done

lemma proof_of_array3_strategy7 [array3_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array3_strategy7"
  apply (intro allI)
  subgoal for sak2 sk sam sm sn si sak sp scubes d
  proof -
  have SR: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  note M = rules.IntArray3.missing_i_merge_to_full[
    where x=sp and m=sm and k=sk and i=si and n=sn
      and planes=scubes and plane="Znth si scubes d"]
  show ?thesis
    using M
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    apply (auto simp: emp_left__plane_rules[OF SR] swap_resources__plane_rules
        Array3Lib_Operations_Internal.plane_addr_def StoreIntAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_front_end_type_def replace_Znth_Znth algebra_simps)
    apply (rule subsetD[OF frame_emp_wand__plane_rules])
    by blast
  qed
  done

end

end
