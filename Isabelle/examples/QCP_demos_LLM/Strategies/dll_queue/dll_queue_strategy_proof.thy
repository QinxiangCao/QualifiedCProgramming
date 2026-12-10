theory dll_queue_strategy_proof
  imports dll_queue_strategy_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: dll_queue_strategy_goal.dll_queue_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_dll_queue_strategy0 [dll_queue_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.dll_queue_strategy0"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.emp_def DerivedNamesSig.allp_def
    DerivedNamesSig.wand_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises h for sp sl0 m
  proof -
    obtain a b where ab: "FunAssertion.SL.join a b m"
      and ua: "FunAssertion.SL.is_unit a"
      and qb: "b \<in> dll_queue_lib.QCP32BE_Operations.store_queue sp sl0"
      using h by blast
    have bm: "b = m"
      using FunAssertion.SL.unit_spec[OF ua FunAssertion.SL.join_comm[OF ab]] .
    show ?thesis
      using ab ua qb bm FunAssertion.SL.unit_spec
      by metis
  qed
  done

lemma proof_of_dll_queue_strategy1 [dll_queue_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.dll_queue_strategy1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.emp_def DerivedNamesSig.allp_def
    DerivedNamesSig.wand_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises h for sp sq sl0 sr m
  proof -
    obtain a b where ab: "FunAssertion.SL.join a b m"
      and ua: "FunAssertion.SL.is_unit a"
      and qb: "b \<in> dll_queue_lib.QCP32BE_Operations.dllseg sp 0 sq sr sl0"
      using h by blast
    have bm: "b = m"
      using FunAssertion.SL.unit_spec[OF ua FunAssertion.SL.join_comm[OF ab]] .
    show ?thesis
      using ab ua qb bm FunAssertion.SL.unit_spec
      by metis
  qed
  done

end

end
