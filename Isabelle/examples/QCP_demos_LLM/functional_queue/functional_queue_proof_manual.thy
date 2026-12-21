theory functional_queue_proof_manual
  imports functional_queue_goal functional_queue_proof_auto "Strategy_sll.sll_strategy_proof" "Strategy_functional_queue.functional_queue_strategy_proof"

  functional_queue_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: functional_queue_goal.functional_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store



lemma functional_queue_list_next_layout:
  "field_address_for_arch CArch.Arch32.ptr_size functional_queue_c_program.ProgramCEnv p
    (COT_base (FET_struct ''list'')) ''next'' = sll_list_next p"
  by (simp add: field_address_for_arch_def check_layout_def layout_matches_def CArch.Arch32.ptr_size_def
    sll_c_program.program_layout_simps functional_queue_c_program.program_layout_simps)

lemma functional_queue_list_data_layout:
  "field_address_for_arch CArch.Arch32.ptr_size functional_queue_c_program.ProgramCEnv p
    (COT_base (FET_struct ''list'')) ''data'' = sll_list_data p"
  by (simp add: field_address_for_arch_def check_layout_def layout_matches_def CArch.Arch32.ptr_size_def
    sll_c_program.program_layout_simps functional_queue_c_program.program_layout_simps)

lemma proof_of_dequeue_entail_wit_2_split_goal_1: "vc.dequeue_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal for x l ql l1 l2
    by (cases l1; auto simp: sll_lib.QCP32BE_Operations.sll.simps
        CNotation.NULL_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_dequeue_entail_wit_2_split_goal_spatial: "vc.dequeue_entail_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal for x l ql l1 l2
    by (cases l1; auto simp: sll_lib.QCP32BE_Operations.sll.simps
        CNotation.NULL_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_dequeue_return_wit_1_split_goal_spatial: "vc.dequeue_return_wit_1_split_goal_spatial"
  unfolding functional_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq)
  apply (intro allI impI)
  subgoal for x l q p2 l1 l2 p1 m
    apply (rule exI[where x=p1])
    apply (rule exI[where x=p2])
    apply (rule exI[where x=l1])
    apply (rule exI[where x=l2])
    by (simp only: append_Cons list.inject sll_lib.QCP32BE_Operations.sep_assoc
        sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue; assumption)
  done

lemma proof_of_enqueue_entail_wit_1 [functional_queue_goal_vc_proofs]: "vc.enqueue_entail_wit_1"
  apply (rule disjI1)
  unfolding functional_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by blast

lemma proof_of_enqueue_return_wit_1 [functional_queue_goal_vc_proofs]: "vc.enqueue_return_wit_1"
  unfolding functional_queue_list_next_layout functional_queue_list_data_layout
  apply (rule disjI1)
  unfolding functional_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq)
  apply (intro allI impI)
  subgoal for l q x p1 l1 l2 p2 m
    apply (rule exI[where x=p1])
    apply (rule exI[where x=p2])
    apply (rule exI[where x=l1])
    apply (rule exI[where x="x # l2"])
    by (simp only: rev.simps append_assoc sll_lib.QCP32BE_Operations.sep_assoc
        sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue; assumption)
  done

lemma proof_of_dequeue_entail_wit_1 [functional_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_1"
  apply (rule disjI1)
  unfolding functional_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by blast

lemma proof_of_dequeue_entail_wit_2 [functional_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for x l ql l1 l2
  proof -
    note P = proof_of_dequeue_entail_wit_2_split_goal_1[THEN spec[where x=x], THEN spec[where x=l], THEN spec[where x=ql], THEN spec[where x=l1], THEN spec[where x=l2]]
    note S = proof_of_dequeue_entail_wit_2_split_goal_spatial[THEN spec[where x=x], THEN spec[where x=l], THEN spec[where x=ql], THEN spec[where x=l1], THEN spec[where x=l2]]
    show ?thesis using P S H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_dequeue_entail_wit_3 [functional_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for x l q ql1 ql2 l1 l2
  proof (cases l1)
    case Nil
    show ?thesis using H(1)
      by (simp add: Nil sll_lib.QCP32BE_Operations.sll.simps CNotation.NULL_def
          sll_lib.QCP32BE_Operations.sep_pure_left sll_lib.QCP32BE_Operations.sep_pure_right
          DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  next
    case (Cons a tail)
    have A: "a = x" using H(2) Cons by simp
    show ?thesis using H Cons A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_dequeue_entail_wit_4_1 [functional_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_4_1"
  apply (rule disjI2)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto

lemma proof_of_dequeue_return_wit_1 [functional_queue_goal_vc_proofs]: "vc.dequeue_return_wit_1"
  using proof_of_dequeue_return_wit_1_split_goal_spatial by blast

end

end
