theory sll_strategy_proof
  imports sll_strategy_goal

  sll_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sll_strategy_goal.sll_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_sll_strategy3 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy3"
  by (simp add: sll_lib.QCP32BE_Operations.sll.simps
      Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.emp_def Interface.DerivedNamesSig.sepcon_def
      Interface.DerivedNamesSig.wand_def CNotation.NULL_def;
    metis FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm)

lemma proof_of_sll_strategy4 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy4"
  by (simp add: sll_lib.QCP32BE_Operations.sll.simps(1)
      Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.emp_def Interface.DerivedNamesSig.sepcon_def
      Interface.DerivedNamesSig.wand_def Interface.DerivedNamesSig.allp_def CNotation.NULL_def;
    metis FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm)

lemma proof_of_sll_strategy5 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy5"
  by (simp add: sll_lib.QCP32BE_Operations.sll.simps(1)
      Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.emp_def Interface.DerivedNamesSig.sepcon_def
      Interface.DerivedNamesSig.wand_def Interface.DerivedNamesSig.allp_def CNotation.NULL_def;
    metis FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm)

lemma proof_of_sll_strategy6 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy6"
  unfolding Interface.DerivedNamesSig.truep_def
      Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.sepcon_def
      Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
        Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises H for sp sx0 sl0 m
  proof -
    obtain u p where U: "FunAssertion.SL.is_unit u"
      and J: "FunAssertion.SL.join u p m"
      and M: "p \<in> sll_lib.QCP32BE_Operations.sll sp (sx0 # sl0)"
      using H by blast
    have E: "p = m" by (rule unit_left_eq__unit_frames[OF U J])
    have JM: "FunAssertion.SL.join u m m" using J E by simp
    have MM: "m \<in> sll_lib.QCP32BE_Operations.sll sp (sx0 # sl0)"
      using M E by simp
    show ?thesis
      apply (rule exI[where x=u], rule exI[where x=m])
      apply (intro conjI)
        apply (rule JM)
       apply (rule U)
      apply (intro allI impI)
      subgoal premises A for sl1 sx1 n r
      proof -
        have N: "FunAssertion.SL.is_unit n" and K: "FunAssertion.SL.join m n r"
          and X: "sx0=sx1" and L: "sl0=sl1" using A by blast+
        have R: "m=r" by (rule FunAssertion.SL.unit_spec[OF N K])
        show ?thesis
          apply (rule exI[where x=u], rule exI[where x=m])
          using JM U MM R X L by blast
      qed
      done
  qed
  done

lemma proof_of_sll_strategy21 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy21"
  proof -
  show ?thesis
  apply (simp only: DerivedNamesSig.truep_def DerivedNamesSig.andp_def)
  apply simp
  apply (intro allI)
  subgoal for sp sl
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    apply (cases sl)
     apply (simp add: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
       DerivedNamesSig.orp_def DerivedNamesSig.truep_def
       sll_lib.QCP32BE_Operations.sll.simps
       sll_lib.QCP32BE_Operations.sep_unit)
    apply (auto simp: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      DerivedNamesSig.orp_def DerivedNamesSig.truep_def DerivedNamesSig.exp_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
      sll_lib.QCP32BE_Operations.sll.simps
      sll_lib.QCP32BE_Operations.sep_unit
      intro: subsetD[OF identity_frame__node_rules] split: if_splits)
    done
  done
qed

lemma proof_of_sll_strategy22 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy22"
  proof -
  show ?thesis
  apply (simp only: DerivedNamesSig.truep_def DerivedNamesSig.andp_def)
  apply simp
  apply (intro allI)
  subgoal for sp sl0 sd sq
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    apply (auto simp: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      DerivedNamesSig.orp_def DerivedNamesSig.truep_def DerivedNamesSig.exp_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
      sll_lib.QCP32BE_Operations.sll.simps
      sll_lib.QCP32BE_Operations.sep_unit
      intro: subsetD[OF identity_frame__node_rules] split: if_splits)
    done
  done
qed

lemma proof_of_sll_strategy14 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy14"
  unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  apply (intro allI impI)
  subgoal premises H for m
    apply (rule exI[where x=m], rule exI[where x=m])
    apply (intro conjI)
      apply (rule unit_self__unit_frames[OF H])
     apply (rule H)
    apply (intro allI impI)
    subgoal premises S for sl p l n h
    proof -
      have E: "h = n" by (rule unit_result__unit_frames[OF H S(1)])
      have N: "sl = []" using S(2) by blast
      obtain u v where UV: "FunAssertion.SL.join u v n"
        "FunAssertion.SL.is_unit u"
        "v \<in> sll_lib.QCP32BE_Operations.sll p l"
        using S(2) by blast
      have SEG: "u \<in> sll_lib.QCP32BE_Operations.sllseg p p sl"
        using UV(2) unfolding N sll_lib.QCP32BE_Operations.sllseg.simps(1)
          Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
          Interface.DerivedNamesSig.emp_def by simp
      show ?thesis using E UV SEG unit_self__unit_frames[OF UV(2)] by blast
    qed
    done
  done

lemma proof_of_sll_strategy15 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy15"
  unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  apply (intro allI impI)
  subgoal premises H for m
    apply (rule exI[where x=m], rule exI[where x=m])
    apply (intro conjI)
      apply (rule unit_self__unit_frames[OF H])
     apply (rule H)
    apply (intro allI impI)
    subgoal premises S for sl sh p n h
    proof -
      have E: "h = n" by (rule unit_result__unit_frames[OF H S(1)])
      have N: "sl = []" using S(2) by blast
      have SEG: "m \<in> sll_lib.QCP32BE_Operations.sllseg p p sl"
        using H unfolding N sll_lib.QCP32BE_Operations.sllseg.simps(1)
          Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
          Interface.DerivedNamesSig.emp_def by simp
      show ?thesis using S E H SEG unit_self__unit_frames[OF H]
        by (blast dest: unit_result__unit_frames)
    qed
    done
  done

lemma proof_of_sll_strategy16 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy16"
  unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  apply (intro allI impI)
  subgoal premises H for m
    apply (rule exI[where x=m], rule exI[where x=m])
    apply (intro conjI)
      apply (rule unit_self__unit_frames[OF H])
     apply (rule H)
    apply (intro allI impI)
    subgoal premises S for sl sq p n h
    proof -
      have E: "h = n" by (rule unit_result__unit_frames[OF H S(1)])
      have N: "sl = []" using S(2) by blast
      have SEG: "m \<in> sll_lib.QCP32BE_Operations.sllbseg p p sl"
        using H unfolding N sll_lib.QCP32BE_Operations.sllbseg.simps(1)
          Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
          Interface.DerivedNamesSig.emp_def by simp
      show ?thesis using S E H SEG unit_self__unit_frames[OF H]
        by (blast dest: unit_result__unit_frames)
    qed
    done
  done

lemma proof_of_sll_strategy17 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy17"
  unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I simp_thms)
  apply (intro allI impI)
  subgoal premises H for m
    apply (rule exI[where x=m], rule exI[where x=m])
    apply (intro conjI)
      apply (rule unit_self__unit_frames[OF H])
     apply (rule H)
    apply (intro allI impI)
    subgoal premises S for sty sl p n h
    proof -
      have E: "h = n" by (rule unit_result__unit_frames[OF H S(1)])
      have N: "sl = []" using S(2) by blast
      have SEG: "m \<in> sll_lib.QCP32BE_Operations.sllbseg p p sl"
        using H unfolding N sll_lib.QCP32BE_Operations.sllbseg.simps(1)
          Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
          Interface.DerivedNamesSig.emp_def by simp
      show ?thesis using S E H SEG unit_self__unit_frames[OF H]
        by (blast dest: unit_result__unit_frames)
    qed
    done
  done

lemma proof_of_sll_strategy18 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy18"
  proof -
  have R: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.truep_def
    Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.allp_def
    Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.coq_prop_def
  apply (simp only: emp_left__unit_frames[OF R] mem_Collect_eq UNIV_I simp_thms)
  unfolding Interface.DerivedNamesSig.sepcon_def
  by (blast intro: FunAssertion.SL.join_comm)
qed

lemma proof_of_sll_strategy19 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy19"
  proof -
  have R: "PrimitiveRuleSig FunAssertion.SL.join FunAssertion.SL.is_unit"
    by unfold_locales
      (use FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
        FunAssertion.SL.join_comm FunAssertion.SL.join_assoc in blast)+
  show ?thesis
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.truep_def
    Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.allp_def
    Interface.DerivedNamesSig.wand_def
    Interface.DerivedNamesSig.coq_prop_def
  apply (simp only: emp_left__unit_frames[OF R] mem_Collect_eq UNIV_I simp_thms)
  unfolding Interface.DerivedNamesSig.sepcon_def
  by (blast intro: FunAssertion.SL.join_comm)
qed

lemma proof_of_sll_strategy20 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy20"
  by (simp add: sll_lib.QCP32BE_Operations.sll.simps(1)
      Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.orp_def Interface.DerivedNamesSig.truep_def
      Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.emp_def
      Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.wand_def
      Interface.DerivedNamesSig.allp_def CNotation.NULL_def;
    metis FunAssertion.SL.unit_join FunAssertion.SL.unit_spec
      FunAssertion.SL.join_comm)

lemma proof_of_sll_strategy7 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy7"
  unfolding Interface.DerivedNamesSig.truep_def
      Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.sepcon_def
      Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
        Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises H for sp sl0 m
  proof -
    obtain u p where U: "FunAssertion.SL.is_unit u"
      and J: "FunAssertion.SL.join u p m"
      and M: "p \<in> sll_lib.QCP32BE_Operations.sll sp sl0"
      using H by blast
    have E: "p=m" by (rule unit_left_eq__unit_frames[OF U J])
    have JM: "FunAssertion.SL.join u m m" using J E by simp
    have MM: "m \<in> sll_lib.QCP32BE_Operations.sll sp sl0" using M E by simp
    show ?thesis
      apply (rule exI[where x=u], rule exI[where x=m])
      apply (intro conjI)
        apply (rule JM)
       apply (rule U)
      apply (intro allI impI)
      subgoal premises A for sl1 n r
      proof -
        have N: "FunAssertion.SL.is_unit n" and K: "FunAssertion.SL.join m n r"
          and L: "sl0=sl1" using A by blast+
        have R: "m=r" by (rule FunAssertion.SL.unit_spec[OF N K])
        show ?thesis
          apply (rule exI[where x=u], rule exI[where x=m])
          using JM U MM R L by blast
      qed
      done
  qed
  done

lemma proof_of_sll_strategy10 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy10"
  proof -
  show ?thesis
  apply (simp only: DerivedNamesSig.truep_def DerivedNamesSig.andp_def)
  apply simp
  apply (intro allI)
  subgoal for sp sx sl
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    apply (auto simp: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      DerivedNamesSig.truep_def DerivedNamesSig.exp_def
      CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
      sll_lib.QCP32BE_Operations.sll.simps
      sll_lib.QCP32BE_Operations.sep_unit
      intro: subsetD[OF identity_frame__node_rules] split: if_splits)
    done
  done
qed

lemma proof_of_sll_strategy11 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy11"
  proof -
  show ?thesis
  apply (simp add: DerivedNamesSig.truep_def DerivedNamesSig.andp_def
    sll_lib.QCP32BE_Operations.sep_unit)
  apply (auto simp: CNotation.NULL_def DerivedNamesSig.emp_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.allp_def DerivedNamesSig.wand_def
    DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
    sll_lib.QCP32BE_Operations.sll.simps
    sll_lib.QCP32BE_Operations.sep_unit
    dest: unit_elim__node_rules
    split: if_splits)
  done
qed

lemma proof_of_sll_strategy8 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy8"
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.orp_def
    Interface.DerivedNamesSig.exp_def Interface.DerivedNamesSig.sepcon_def
    Interface.DerivedNamesSig.emp_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises H for sp sl m
  proof -
    obtain v p where V: "FunAssertion.SL.is_unit v"
      and J: "FunAssertion.SL.join v p m"
      and M: "p \<in> sll_lib.QCP32BE_Operations.sll sp sl"
      and NZ: "sp \<noteq> 0" using H by blast
    have E: "p=m" by (rule unit_elim__node_rules[OF V J])
    have JM: "FunAssertion.SL.join v m m" using J E by simp
    have MM: "m \<in> sll_lib.QCP32BE_Operations.sll sp sl" using M E by simp
    have NZ': "sp \<noteq> CNotation.NULL" using NZ by (simp add: CNotation.NULL_def)
    have N: "sl \<noteq> []"
      using sll_lib.QCP32BE_Operations.sll_not_zero'[OF NZ'] MM
      unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.coq_prop_def by blast
    obtain sx sl0 where L: "sl=sx#sl0" using N by (cases sl) auto
    obtain u where U: "FunAssertion.SL.is_unit u"
      and K: "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join by blast
    show ?thesis
      apply (rule exI[where x=sx], rule exI[where x=sl0])
      apply (rule exI[where x=m], rule exI[where x=u])
      apply (intro conjI)
        apply (rule K)
        using NZ apply blast
        apply (rule L)
       apply (rule exI[where x=v], rule exI[where x=m])
       using JM V MM L apply blast
      using U
      by (auto simp: Interface.DerivedNamesSig.allp_def
        intro: unit_wand__node_rules[OF subset_refl])
  qed
  done

lemma proof_of_sll_strategy9 [sll_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.sll_strategy9"
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.truep_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.coq_prop_def Interface.DerivedNamesSig.orp_def
    Interface.DerivedNamesSig.sepcon_def Interface.DerivedNamesSig.emp_def
    Interface.DerivedNamesSig.allp_def Interface.DerivedNamesSig.wand_def
  apply (simp only: mem_Collect_eq UNIV_I HOL.simp_thms)
  apply (intro allI impI)
  subgoal premises H for sp m
  proof -
    have UM: "FunAssertion.SL.is_unit m" and NZ: "sp \<noteq> 0" using H by blast+
    obtain u where U: "FunAssertion.SL.is_unit u"
      and K: "FunAssertion.SL.join m u m"
      using FunAssertion.SL.unit_join by blast
    show ?thesis
      apply (rule exI[where x=m], rule exI[where x=u])
      apply (intro conjI)
         apply (rule K)
        using NZ apply blast
       apply (rule UM)
      apply (intro allI impI)
      subgoal premises A for sl sx sl0 n r
      proof -
        have NR: "n=r" using A U by (blast dest: unit_left_eq__unit_frames)
        show ?thesis using A NR by blast
      qed
      done
  qed
  done

end

end
