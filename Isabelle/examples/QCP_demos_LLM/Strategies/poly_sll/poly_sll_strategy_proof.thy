theory poly_sll_strategy_proof
  imports poly_sll_strategy_goal

  poly_sll_strategy_proof_lib
begin

context
  fixes spoly_x5f_sll_x5f_strategy1_type_sA :: "'spoly_x5f_sll_x5f_strategy1_sA itself"
    and spoly_x5f_sll_x5f_strategy2_type_sA :: "'spoly_x5f_sll_x5f_strategy2_sA itself"
    and spoly_x5f_sll_x5f_strategy4_type_sA :: "'spoly_x5f_sll_x5f_strategy4_sA itself"
    and spoly_x5f_sll_x5f_strategy5_type_sA :: "'spoly_x5f_sll_x5f_strategy5_sA itself"
    and spoly_x5f_sll_x5f_strategy16_type_sA :: "'spoly_x5f_sll_x5f_strategy16_sA itself"
    and spoly_x5f_sll_x5f_strategy17_type_sA :: "'spoly_x5f_sll_x5f_strategy17_sA itself"
    and spoly_x5f_sll_x5f_strategy18_type_sA :: "'spoly_x5f_sll_x5f_strategy18_sA itself"
    and spoly_x5f_sll_x5f_strategy19_type_sA :: "'spoly_x5f_sll_x5f_strategy19_sA itself"
    and spoly_x5f_sll_x5f_strategy7_type_sA :: "'spoly_x5f_sll_x5f_strategy7_sA itself"
    and spoly_x5f_sll_x5f_strategy10_type_sA :: "'spoly_x5f_sll_x5f_strategy10_sA itself"
    and spoly_x5f_sll_x5f_strategy11_type_sA :: "'spoly_x5f_sll_x5f_strategy11_sA itself"
    and spoly_x5f_sll_x5f_strategy12_type_sA :: "'spoly_x5f_sll_x5f_strategy12_sA itself"
    and spoly_x5f_sll_x5f_strategy8_type_sA :: "'spoly_x5f_sll_x5f_strategy8_sA itself"
    and spoly_x5f_sll_x5f_strategy9_type_sA :: "'spoly_x5f_sll_x5f_strategy9_sA itself"
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: poly_sll_strategy_goal.poly_sll_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_poly_sll_strategy1 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy1 TYPE('spoly_x5f_sll_x5f_strategy1_sA)"
  by (simp only: poly_sll_lib.QCP32BE_Operations.sll_para_def
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    mem_Collect_eq UNIV_I HOL.simp_thms Collect_mem_eq poly_sll_lib.QCP32BE_Operations.sep_unit;
    simp only: DerivedNamesSig.derivable1_def subset_iff[symmetric];
    intro allI; rule frame_wand_unit__units_equalities)

lemma proof_of_poly_sll_strategy2 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy2 TYPE('spoly_x5f_sll_x5f_strategy2_sA)"
  by (simp only: poly_sll_lib.QCP32BE_Operations.sll_para_def
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    mem_Collect_eq UNIV_I HOL.simp_thms Collect_mem_eq poly_sll_lib.QCP32BE_Operations.sep_unit;
    simp only: DerivedNamesSig.derivable1_def subset_iff[symmetric];
    intro allI; rule frame_wand_unit__units_equalities)

lemma proof_of_poly_sll_strategy4 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy4 TYPE('spoly_x5f_sll_x5f_strategy4_sA)"
  apply (intro allI)
  subgoal for sl storeA
    by (cases sl; simp add: CNotation.NULL_def DerivedNamesSig.derivable1_def
      DerivedNamesSig.truep_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      subset_iff[symmetric] wand_unit__units_equalities)
  done

lemma proof_of_poly_sll_strategy5 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy5 TYPE('spoly_x5f_sll_x5f_strategy5_sA)"
  apply (simp only: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
    mem_Collect_eq UNIV_I HOL.simp_thms Collect_mem_eq
    poly_sll_lib.QCP32BE_Operations.sep_unit)
  apply (unfold DerivedNamesSig.derivable1_def
    DerivedNamesSig.allp_def DerivedNamesSig.wand_def DerivedNamesSig.emp_def
    DerivedNamesSig.coq_prop_def)
  by (auto simp: CNotation.NULL_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.emp_def;
    metis FunAssertion.SL.unit_spec FunAssertion.SL.join_comm)

lemma proof_of_poly_sll_strategy16 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy16 TYPE('spoly_x5f_sll_x5f_strategy16_sA)"
  unfolding DerivedNamesSig.derivable1_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.emp_def DerivedNamesSig.allp_def DerivedNamesSig.wand_def
    DerivedNamesSig.coq_prop_def
  by (simp only: mem_Collect_eq UNIV_I HOL.simp_thms; intro allI;
    rule equality_resource__units_equalities)

lemma proof_of_poly_sll_strategy17 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy17 TYPE('spoly_x5f_sll_x5f_strategy17_sA)"
  proof -
  let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
  let ?list = "poly_sll_lib.QCP32BE_Operations.sll"
  let ?seg = "poly_sll_lib.QCP32BE_Operations.sllseg"
  have dup: "?sep (store_ptr d h) (store_ptr d k) = {}" for d h k
    using rules.dup_store_ptr[of d h k]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
  have empty: "?sep (?seg storeA p p (a # xs)) (?list storeA p ys) = {}"
    for storeA :: "int \<Rightarrow> 'spoly_x5f_sll_x5f_strategy17_sA \<Rightarrow> FunAssertion.SL.model Model_L"
      and p a xs ys
  proof (cases ys)
    case Nil
    then show ?thesis
      by (auto simp only: poly_sll_lib.QCP32BE_Operations.sllseg.simps
        poly_sll_lib.QCP32BE_Operations.sll.simps
        DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def mem_Collect_eq)
  next
    case (Cons b zs)
    show ?thesis
    proof (rule set_eqI, rule iffI)
      fix m
      assume "m \<in> ?sep (?seg storeA p p (a # xs)) (?list storeA p ys)"
      then obtain u v where H: "FunAssertion.SL.join u v m"
        "u \<in> ?seg storeA p p (a # xs)" "v \<in> ?list storeA p ys"
        unfolding DerivedNamesSig.sepcon_def by blast
      from H(2) obtain h q where U:
        "u \<in> ?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) h)
          (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) q)
            (?sep (storeA h a) (?seg storeA q p xs)))"
        by (auto simp only: poly_sll_lib.QCP32BE_Operations.sllseg.simps
          poly_sll_lib.QCP32BE_Operations.sep_assoc
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.exp_def mem_Collect_eq)
      from H(3) obtain k r where V:
        "v \<in> ?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) k)
          (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) r)
            (?sep (storeA k b) (?list storeA r zs)))"
        by (auto simp only: Cons poly_sll_lib.QCP32BE_Operations.sll.simps
          poly_sll_lib.QCP32BE_Operations.sep_assoc
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.exp_def mem_Collect_eq)
      have "m \<in> ?sep
        (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) h)
          (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) q)
            (?sep (storeA h a) (?seg storeA q p xs))))
        (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) k)
          (?sep (store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) r)
            (?sep (storeA k b) (?list storeA r zs))))"
        using H(1) U V unfolding DerivedNamesSig.sepcon_def by blast
      then show "m \<in> {}"
        by (simp only: sep_interchange__list_resources dup poly_sll_lib.QCP32BE_Operations.sep_empty)
    next
      fix m :: "FunAssertion.SL.model"
      assume "m \<in> {}"
      then show "m \<in> ?sep (?seg storeA p p (a # xs)) (?list storeA p ys)" by simp
    qed
  qed
  show ?thesis
    apply (intro allI)
    subgoal for xs storeA ys p
      apply (cases xs)
       apply (simp only: poly_sll_lib.QCP32BE_Operations.sllseg.simps
        truth_and__list_resources pure_truth_and__list_resources HOL.simp_thms
        poly_sll_lib.QCP32BE_Operations.sep_unit)
       apply (use frame_unit_wand__list_resources in \<open>auto simp only:
        DerivedNamesSig.derivable1_def subset_iff\<close>)
      apply (simp only: poly_sll_lib.QCP32BE_Operations.sep_unit empty
        truth_and__list_resources
        DerivedNamesSig.derivable1_def)
      by simp
    done
qed

lemma proof_of_poly_sll_strategy18 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy18 TYPE('spoly_x5f_sll_x5f_strategy18_sA)"
  apply (simp only: truth_and__units_equalities poly_sll_lib.QCP32BE_Operations.sep_unit)
  apply (simp only: DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.allp_def
    DerivedNamesSig.derivable1_def mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (simp only: poly_sll_lib.QCP32BE_Operations.sep_unit
    DerivedNamesSig.sepcon_def DerivedNamesSig.wand_def
    DerivedNamesSig.emp_def mem_Collect_eq)
  using FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
    FunAssertion.SL.join_comm
  by (auto simp: poly_sll_lib.QCP32BE_Operations.sllseg.simps
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.emp_def
    poly_sll_lib.QCP32BE_Operations.sep_unit)

lemma proof_of_poly_sll_strategy19 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy19 TYPE('spoly_x5f_sll_x5f_strategy19_sA)"
  by (simp add: poly_sll_lib.QCP32BE_Operations.sll_para_def
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    DerivedNamesSig.derivable1_def subset_iff[symmetric] emp_wand_subset__units_equalities)

lemma proof_of_poly_sll_strategy7 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy7 TYPE('spoly_x5f_sll_x5f_strategy7_sA)"
  unfolding DerivedNamesSig.derivable1_def
    DerivedNamesSig.andp_def DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def
    DerivedNamesSig.emp_def DerivedNamesSig.allp_def DerivedNamesSig.wand_def
    DerivedNamesSig.coq_prop_def
  by (simp only: mem_Collect_eq UNIV_I HOL.simp_thms; intro allI;
    rule equality_resource__units_equalities)

lemma proof_of_poly_sll_strategy10 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy10 TYPE('spoly_x5f_sll_x5f_strategy10_sA)"
  apply (simp only: DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I poly_sll_lib.QCP32BE_Operations.sep_unit HOL.simp_thms Collect_mem_eq entails_subset__list_resources)
  apply (intro allI)
  by (auto simp only: DerivedNamesSig.derivable1_def poly_sll_lib.QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      mem_Collect_eq CommonAssertion.DerivedPred_Operations_Internal.poly_store_def front_end_type.simps HOL.simp_thms
      wand_unit__list_resources poly_sll_lib.QCP32BE_Operations.sep_unit sep_swap__list_resources)

lemma proof_of_poly_sll_strategy11 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy11 TYPE('spoly_x5f_sll_x5f_strategy11_sA)"
  apply (simp only: DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I poly_sll_lib.QCP32BE_Operations.sep_unit HOL.simp_thms Collect_mem_eq)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def DerivedNamesSig.wand_def DerivedNamesSig.emp_def
  apply (intro allI impI)
  by (auto simp only: mem_Collect_eq poly_sll_lib.QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def front_end_type.simps HOL.simp_thms poly_sll_lib.QCP32BE_Operations.sep_unit sep_swap__list_resources CNotation.NULL_def
      dest: FunAssertion.SL.join_comm FunAssertion.SL.unit_spec)

lemma proof_of_poly_sll_strategy12 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy12 TYPE('spoly_x5f_sll_x5f_strategy12_sA)"
  proof -
  have merge: "DerivedNamesSig.sepcon FunAssertion.SL.join
      (poly_sll_lib.QCP32BE_Operations.sllseg storeA p q xs)
      (poly_sll_lib.QCP32BE_Operations.sll storeA q ys)
      \<subseteq> poly_sll_lib.QCP32BE_Operations.sll storeA p (xs @ ys)"
    for storeA :: "int \<Rightarrow> 'spoly_x5f_sll_x5f_strategy12_sA \<Rightarrow> FunAssertion.SL.model Model_L"
      and p q xs ys
    using poly_sll_lib.QCP32BE_Operations.sllseg_sll[of storeA p q xs ys]
    unfolding DerivedNamesSig.derivable1_def by blast
  show ?thesis
    apply (simp only: truth_and__list_resources poly_sll_lib.QCP32BE_Operations.sep_unit)
    apply (simp only: DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.allp_def
      DerivedNamesSig.derivable1_def mem_Collect_eq UNIV_I HOL.simp_thms
      poly_sll_lib.QCP32BE_Operations.sep_unit
      poly_sll_lib.QCP32BE_Operations.append_def)
    apply (simp only: DerivedNamesSig.sepcon_def DerivedNamesSig.wand_def
      DerivedNamesSig.emp_def mem_Collect_eq)
    using merge[unfolded DerivedNamesSig.sepcon_def]
    by blast
qed

lemma proof_of_poly_sll_strategy8 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy8 TYPE('spoly_x5f_sll_x5f_strategy8_sA)"
  apply (simp only: DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I poly_sll_lib.QCP32BE_Operations.sep_unit HOL.simp_thms Collect_mem_eq entails_subset__list_resources)
  apply (intro allI)
  subgoal for sp sl sstoreA
    by (cases sl; auto simp only: DerivedNamesSig.derivable1_def poly_sll_lib.QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.orp_def DerivedNamesSig.exp_def mem_Collect_eq CNotation.NULL_def
        wand_unit__list_resources poly_sll_lib.QCP32BE_Operations.sep_unit)
  done

lemma proof_of_poly_sll_strategy9 [poly_sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.poly_sll_strategy9 TYPE('spoly_x5f_sll_x5f_strategy9_sA)"
  apply (simp only: DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I poly_sll_lib.QCP32BE_Operations.sep_unit HOL.simp_thms Collect_mem_eq entails_subset__list_resources)
  apply (intro allI)
  apply (rule append_unit__list_resources)
  unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def DerivedNamesSig.emp_def
  by (auto simp only: mem_Collect_eq DerivedNamesSig.coq_prop_def DerivedNamesSig.orp_def DerivedNamesSig.andp_def
      dest: FunAssertion.SL.join_comm FunAssertion.SL.unit_spec)

end

end
