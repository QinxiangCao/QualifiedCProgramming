theory dll_queue_proof_manual
  imports dll_queue_goal dll_queue_proof_auto "Strategy_dll_queue.dll_queue_strategy_proof"

  dll_queue_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: dll_queue_goal.dll_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_enqueue_return_wit_1_split_goal_spatial: "vc.enqueue_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal for l q x qh qt p
    by (cases l;
      auto simp: dll_queue_lib.QCP32BE_Operations.store_queue_def
        DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def CNotation.NULL_def
        sll_lib.QCP32BE_Operations.sep_pure_left sll_lib.QCP32BE_Operations.sep_pure_right
        sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm
        sep_left_comm__queue_resources)
  done

lemma proof_of_enqueue_return_wit_2_split_goal_spatial: "vc.enqueue_return_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for l q x l0 tv t hd tn tp p
  proof -
    let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    let ?D = "\<lambda>a v. rules.store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const a (FET_alias ''list'')) ''data''))) v"
    let ?N = "\<lambda>a v. rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const a (FET_alias ''list'')) ''next''))) v"
    let ?V = "\<lambda>a v. rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const a (FET_alias ''list'')) ''prev''))) v"
    let ?S = "dll_queue_lib.QCP32BE_Operations.dllseg"
    have T: "?sep (?sep (?D t tv) (?N t p)) (?V t tp) \<subseteq> ?S t p tp t [tv]"
      using dll_queue_lib.QCP32BE_Operations.dllseg_len1[where x=t and a=tv and nx=p and px=tp] h(6)
      by (simp add: DerivedNamesSig.derivable1_def CNotation.NULL_def subset_iff)
    have P: "?sep (?sep (?D p x) (?N p 0)) (?V p t) \<subseteq> ?S p 0 t p [x]"
      using dll_queue_lib.QCP32BE_Operations.dllseg_len1[where x=p and a=x and nx=0 and px=t] h(5)
      by (simp add: DerivedNamesSig.derivable1_def CNotation.NULL_def subset_iff)
    have J1: "?sep (?S hd t 0 tp l0) (?S t p tp t [tv]) \<subseteq> ?S hd p 0 t (l0 @ [tv])"
      by (rule dll_queue_lib.QCP32BE_Operations.dllseg_dllseg
        [unfolded DerivedNamesSig.derivable1_def, folded subset_iff])
    have J2: "?sep (?S hd p 0 t (l0 @ [tv])) (?S p 0 t p [x]) \<subseteq> ?S hd 0 0 p ((l0 @ [tv]) @ [x])"
      by (rule dll_queue_lib.QCP32BE_Operations.dllseg_dllseg
        [unfolded DerivedNamesSig.derivable1_def, folded subset_iff])
    let ?NT = "?sep (?sep (?D t tv) (?N t p)) (?V t tp)"
    let ?NP = "?sep (?sep (?D p x) (?N p 0)) (?V p t)"
    have L: "?sep (?S hd t 0 tp l0) ?NT \<subseteq> ?S hd p 0 t (l0 @ [tv])"
      by (rule subset_trans[OF sll_lib.QCP32BE_Operations.sep_subset[OF T] J1])
    have A: "?sep (?sep (?S hd t 0 tp l0) ?NT) ?NP \<subseteq> ?S hd 0 0 p ((l0 @ [tv]) @ [x])"
      by (rule subset_trans[OF sep_mono__queue_resources[OF L P] J2])
    show ?thesis
      apply (unfold DerivedNamesSig.derivable1_def)
      apply (intro allI impI)
      subgoal premises m for heap
      proof -
        have F: "heap \<in> ?sep (?sep (rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const q (FET_alias ''queue'')) ''head''))) hd) (rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const q (FET_alias ''queue'')) ''tail''))) p)) (?S hd 0 0 p ((l0 @ [tv]) @ [x]))"
          using m sll_lib.QCP32BE_Operations.sep_subset[OF A, where A="?sep (rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const q (FET_alias ''queue'')) ''head''))) hd) (rules.store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const q (FET_alias ''queue'')) ''tail''))) p)"]
          by (simp only: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue_resources; blast)
        show ?thesis
          unfolding dll_queue_lib.QCP32BE_Operations.store_queue_def DerivedNamesSig.exp_def
          apply (simp only: mem_Collect_eq)
          apply (rule exI[where x=hd], rule exI[where x=p])
          using F h(8) by (simp add: CNotation.NULL_def)
      qed
      done
  qed
  done

lemma proof_of_dequeue_return_wit_1_split_goal_spatial: "vc.dequeue_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal for l q hd tl nx
    by (cases l; auto simp: dll_queue_lib.QCP32BE_Operations.store_queue_def
      DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      sll_lib.QCP32BE_Operations.sep_pure_left sll_lib.QCP32BE_Operations.sep_pure_right
      sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm
      sep_left_comm__queue_resources CNotation.NULL_def)
  done

lemma proof_of_dequeue_return_wit_2_split_goal_spatial: "vc.dequeue_return_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for l q hd tl v nx rest
  apply (unfold dll_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def mem_Collect_eq)
  apply (intro allI impI)
  apply (rule exI[where x=hd], rule exI[where x=tl])
  apply (simp only: h(4) dll_queue_lib.QCP32BE_Operations.dllseg.simps
    sll_lib.QCP32BE_Operations.sep_pure_right sll_lib.QCP32BE_Operations.sep_exp_right)
  apply (unfold DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def mem_Collect_eq)
  using h(3)
  by (auto simp: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm
    sep_left_comm__queue_resources CNotation.NULL_def)
  done

lemma proof_of_enqueue_entail_wit_1 [dll_queue_goal_vc_proofs]: "vc.enqueue_entail_wit_1"
  apply (rule disjI1)
  by (auto simp only: dll_queue_lib.QCP32BE_Operations.store_queue_def
      DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def CNotation.NULL_def
      mem_Collect_eq sep_left_comm__queue_resources
      sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm)

lemma proof_of_enqueue_entail_wit_2 [dll_queue_goal_vc_proofs]: "vc.enqueue_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises guards for l hd tl p
  proof -
    note D = dll_queue_lib.QCP32BE_Operations.dllseg_head_neq_destruct_tail
      [where x=hd and y=0 and px=0 and py=tl and l=l, OF guards(1)]
    show ?thesis
      apply (unfold DerivedNamesSig.derivable1_def)
      apply (intro allI impI)
      subgoal premises H for m
      using D[unfolded DerivedNamesSig.derivable1_def, rule_format, OF H] guards(2) guards(1)
      apply (simp only: andp_assoc__queue_resources DerivedNamesSig.exp_def
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
      apply (elim exE conjE)
      subgoal for z l0 a
        apply (rule exI[where x=l0])
        apply (rule exI[where x=a])
        apply (rule exI[where x=z])
        by (auto simp: sll_lib.QCP32BE_Operations.sep_assoc
          sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue_resources)
      done
      done
  qed
  done

lemma proof_of_enqueue_return_wit_1 [dll_queue_goal_vc_proofs]: "vc.enqueue_return_wit_1"
  by (rule disjI2; rule proof_of_enqueue_return_wit_1_split_goal_spatial)

lemma proof_of_enqueue_return_wit_2 [dll_queue_goal_vc_proofs]: "vc.enqueue_return_wit_2"
  by (rule disjI2; rule proof_of_enqueue_return_wit_2_split_goal_spatial)

lemma proof_of_dequeue_entail_wit_1 [dll_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_1"
  apply (rule disjI1)
  by (simp only: andp_assoc__queue_resources dll_queue_lib.QCP32BE_Operations.store_queue_def
      dll_queue_lib.QCP32BE_Operations.dllseg.simps
      sll_lib.QCP32BE_Operations.sep_exp_left sll_lib.QCP32BE_Operations.sep_exp_right
      sll_lib.QCP32BE_Operations.sep_pure_left sll_lib.QCP32BE_Operations.sep_pure_right;
      auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def CNotation.NULL_def
      sep_left_comm__queue_resources
      sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm split: if_splits)

lemma proof_of_dequeue_entail_wit_2 [dll_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for l hd tl n
    by (cases l; simp only: andp_assoc__queue_resources dll_queue_lib.QCP32BE_Operations.dllseg.simps
      sll_lib.QCP32BE_Operations.sep_exp_left sll_lib.QCP32BE_Operations.sep_exp_right
      sll_lib.QCP32BE_Operations.sep_pure_left sll_lib.QCP32BE_Operations.sep_pure_right;
      auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def CNotation.NULL_def
      sep_left_comm__queue_resources
      sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm split: if_splits)
  done

lemma proof_of_dequeue_return_wit_1 [dll_queue_goal_vc_proofs]: "vc.dequeue_return_wit_1"
  by (rule disjI2; rule proof_of_dequeue_return_wit_1_split_goal_spatial)

lemma proof_of_dequeue_return_wit_2 [dll_queue_goal_vc_proofs]: "vc.dequeue_return_wit_2"
  by (rule disjI2; rule proof_of_dequeue_return_wit_2_split_goal_spatial)

end

end
