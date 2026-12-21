theory sll_queue_proof_manual
  imports sll_queue_goal sll_queue_proof_auto "Strategy_sll.sll_strategy_proof" "Strategy_sll_queue.sll_queue_strategy_proof"

  sll_queue_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sll_queue_goal.sll_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma queue_shared_next: "sll_queue_list_next p = sll_list_next p"
  by (simp add: field_address_for_arch_def check_layout_def layout_matches_def CArch.Arch32.ptr_size_def
    sll_c_program.program_layout_simps sll_queue_c_program.program_layout_simps)

lemma queue_shared_data: "sll_queue_list_data p = sll_list_data p"
  by (simp add: field_address_for_arch_def check_layout_def layout_matches_def CArch.Arch32.ptr_size_def
    sll_c_program.program_layout_simps sll_queue_c_program.program_layout_simps)

lemma proof_of_enqueue_return_wit_1_split_goal_spatial: "vc.enqueue_return_wit_1_split_goal_spatial"
  proof (intro allI impI)
  fix l :: "int list" and q x h t r n d :: int
  assume xb: "x \<le> 2147483647" and db: "d \<le> 2147483647"
    and xl: "x \<ge> -2147483648" and dl: "d \<ge> -2147483648"
    and rn: "r \<noteq> 0" and nz: "n = 0" and dz: "d = 0" and tn: "t \<noteq> 0"
  let ?D = "rules.store_int (sll_queue_list_data t) x"
  let ?N = "rules.store_ptr (sll_queue_list_next t) r"
  let ?RD = "rules.store_int (sll_queue_list_data r) d"
  let ?RN = "rules.store_ptr (sll_queue_list_next r) n"
  let ?H = "rules.store_ptr (sll_queue_queue_head q) h"
  let ?T = "rules.store_ptr (sll_queue_queue_tail q) r"
  let ?S = "sll_lib.QCP32BE_Operations.sllseg h t l"
  let ?S1 = "sll_lib.QCP32BE_Operations.sllseg t r [x]"
  let ?S2 = "sll_lib.QCP32BE_Operations.sllseg h r (l @ [x])"
  have nonnull: "t \<noteq> CNotation.NULL" using tn unfolding CNotation.NULL_def by simp
  have one: "DerivedNamesSig.sepcon FunAssertion.SL.join ?D ?N \<subseteq> ?S1"
    using sll_lib.QCP32BE_Operations.sllseg_len1[OF nonnull, where a=x and y=r]
    unfolding queue_shared_data queue_shared_next DerivedNamesSig.derivable1_def by blast
  have join: "DerivedNamesSig.sepcon FunAssertion.SL.join ?S ?S1 \<subseteq> ?S2"
    using sll_lib.QCP32BE_Operations.sllseg_sllseg
    unfolding DerivedNamesSig.derivable1_def by blast
  have combined: "DerivedNamesSig.sepcon FunAssertion.SL.join ?S (DerivedNamesSig.sepcon FunAssertion.SL.join ?D ?N) \<subseteq> ?S2"
    using sll_lib.QCP32BE_Operations.sep_subset[OF one] join by blast
  have frame: "DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join ?RN ?RD) ?H) ?T)
      (DerivedNamesSig.sepcon FunAssertion.SL.join ?S (DerivedNamesSig.sepcon FunAssertion.SL.join ?D ?N)) \<subseteq>
      DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join ?RN ?RD) ?H) ?T) ?S2"
    by (rule sll_lib.QCP32BE_Operations.sep_subset[OF combined])
  show "DerivedNamesSig.derivable1
    (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join (DerivedNamesSig.sepcon FunAssertion.SL.join ?RN ?RD) ?H) ?T) ?D) ?N) ?S)
    (sll_queue_lib.QCP32BE_Operations.store_queue q (l @ [x]))"
    using frame rn
    unfolding DerivedNamesSig.derivable1_def sll_queue_lib.QCP32BE_Operations.store_queue_def
      DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (simp only: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue mem_Collect_eq; blast)
qed

lemma proof_of_dequeue_return_wit_1_split_goal_spatial: "vc.dequeue_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  apply (unfold sll_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  apply (intro allI impI)
  subgoal for l q oldhead tail u v head m
    apply (rule exI[where x=head], rule exI[where x=tail],
      rule exI[where x=u], rule exI[where x=v])
    by (simp only: HOL.simp_thms sll_lib.QCP32BE_Operations.sep_assoc
      sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue)
  done

lemma proof_of_init_empty_queue_return_wit_1_split_goal_spatial: "vc.init_empty_queue_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  unfolding sll_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
  apply (intro allI impI)
  apply (simp only: mem_Collect_eq)
  subgoal premises h for q rh rt t n d m
  proof -
    show ?thesis
      apply (rule exI[of _ t], rule exI[of _ t], rule exI[of _ d], rule exI[of _ n])
      using h
      by (simp add: sll_lib.QCP32BE_Operations.sllseg.simps
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        sll_lib.QCP32BE_Operations.sep_unit
        sll_lib.QCP32BE_Operations.sep_assoc
        sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue)
  qed
  done

lemma proof_of_enqueue_entail_wit_1 [sll_queue_goal_vc_proofs]: "vc.enqueue_entail_wit_1"
  unfolding sll_queue_lib.QCP32BE_Operations.store_queue_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  by (simp only: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue mem_Collect_eq; blast)

lemma proof_of_enqueue_return_wit_1 [sll_queue_goal_vc_proofs]: "vc.enqueue_return_wit_1"
  using proof_of_enqueue_return_wit_1_split_goal_spatial by blast

lemma proof_of_dequeue_entail_wit_1 [sll_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI)
  apply (simp only: sll_queue_lib.QCP32BE_Operations.store_queue_def
    sll_lib.QCP32BE_Operations.sllseg.simps(2) queue_shared_data queue_shared_next
    sll_lib.QCP32BE_Operations.sep_pure_left
    sll_lib.QCP32BE_Operations.sep_pure_right
    sll_lib.QCP32BE_Operations.sep_exp_left
    sll_lib.QCP32BE_Operations.sep_exp_right)
  apply (unfold DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def CNotation.NULL_def mem_Collect_eq)
  apply (intro allI impI)
  apply (elim exE conjE)
  subgoal for x l q m head tail u v z
    apply (rule exI[where x=head], rule exI[where x=tail], rule exI[where x=u],
      rule exI[where x=v], rule exI[where x=z])
    by (simp only: HOL.simp_thms sll_lib.QCP32BE_Operations.sep_assoc
      sll_lib.QCP32BE_Operations.sep_comm sep_left_comm__queue)
  done

lemma proof_of_dequeue_return_wit_1 [sll_queue_goal_vc_proofs]: "vc.dequeue_return_wit_1"
  using proof_of_dequeue_return_wit_1_split_goal_spatial by blast

lemma proof_of_init_empty_queue_return_wit_1 [sll_queue_goal_vc_proofs]: "vc.init_empty_queue_return_wit_1"
  using proof_of_init_empty_queue_return_wit_1_split_goal_spatial by blast

end

end
