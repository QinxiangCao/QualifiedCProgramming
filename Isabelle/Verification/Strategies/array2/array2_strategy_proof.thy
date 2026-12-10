theory array2_strategy_proof
  imports array2_strategy_goal

  array2_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: array2_strategy_goal.array2_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_array2_strategy1 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy1"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sj sm si sn p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: IntArray2.full_split_to_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: IntArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreIntAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_strategy6 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy6"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sj sm si sn p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: IntArray2.full_split_to_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: IntArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreIntAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_strategy7 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy7"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sw sm sn si sj p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    have sw: "sw = sm" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: IntArray2.full_split_to_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row sw mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: IntArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreIntAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_strategy4 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy4"
  unfolding
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.allp_def
    DerivedNamesSig.derivable1_def
  by (simp only: UNIV_I simp_thms Collect_mem_eq emp_sep__matrix_ramification;
      auto simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def
        dest: FunAssertion.SL.unit_spec)

lemma proof_of_array2_strategy5 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy5"
  unfolding
    DerivedNamesSig.truep_def DerivedNamesSig.andp_def
    DerivedNamesSig.derivable1_def
  by (simp only: UNIV_I simp_thms Collect_mem_eq emp_sep__matrix_ramification;
      auto simp: DerivedNamesSig.wand_def DerivedNamesSig.emp_def
        dest: FunAssertion.SL.unit_spec)

lemma proof_of_array2_strategy2 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy2"
  proof -
  have merge: "0 \<le> i \<Longrightarrow> i < n \<Longrightarrow>
      DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.full (p + i*m*4) m (Znth i rows d))
          (IntArray2.missing_i p i 0 n m rows)) (IntArray2.full p n m rows)"
    for i n p m rows d
    using rules.IntArray2.missing_i_merge_to_full[where i=i and n=n and x=p and m=m
      and row="Znth i rows d" and rows=rows]
    by (simp add: Array2Lib_Operations_Internal.row_addr_def StoreIntAsElement_Internal.sizeA_def
        Positional.replace_Znth_Znth c_layout_operations_Internal.sizeof_int)
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def c_layout_operations_Internal.sizeof_int
    apply (intro allI impI)
    subgoal premises H for si sn sm sp rows d h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def by (auto split: if_splits)
      obtain e a ab b where
          eu: "FunAssertion.SL.is_unit e"
          and am: "a \<in> IntArray2.missing_i sp si 0 sn sm rows"
          and br: "b \<in> IntArray.full
            (sp + si*sm*4) sm (Znth si rows d)"
          and ea: "FunAssertion.SL.join e a ab"
          and ab: "FunAssertion.SL.join ab b h"
        using H
        unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
        by auto
      have eq: "a = ab"
        by (rule FunAssertion.SL.unit_spec[OF eu
              FunAssertion.SL.join_comm[OF ea]])
      have ba: "FunAssertion.SL.join b a h"
        using FunAssertion.SL.join_comm[OF ab] eq by simp
      have hf: "h \<in> IntArray2.full sp sn sm rows"
        using merge[OF lo hi] ba br am
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
        by blast
      obtain u where uu: "FunAssertion.SL.is_unit u"
          and hu: "FunAssertion.SL.join h u h"
        using FunAssertion.SL.unit_join[rule_format, of h] by blast
      have uh: "FunAssertion.SL.join u h h"
        by (rule FunAssertion.SL.join_comm[OF hu])
      have prefix: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (IntArray2.full sp sn sm rows)"
        using uh uu hf unfolding DerivedNamesSig.sepcon_def by blast
      have identity: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (Collect FunAssertion.SL.is_unit)"
      proof (unfold DerivedNamesSig.wand_def, clarsimp)
        fix e r
        assume j: "FunAssertion.SL.join u e r"
          and e: "FunAssertion.SL.is_unit e"
        have "u = r" by (rule FunAssertion.SL.unit_spec[OF e j])
        then show "FunAssertion.SL.is_unit r" using uu by simp
      qed
      show ?thesis
        using prefix identity hu
        by (auto simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
          DerivedNamesSig.emp_def DerivedNamesSig.sepcon_def)
    qed
    done
qed

lemma proof_of_array2_strategy8 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy8"
  proof -
  have merge: "0 \<le> i \<Longrightarrow> i < n \<Longrightarrow>
      DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.full (p + i*m*4) m (Znth i rows d))
          (IntArray2.missing_i p i 0 n m rows)) (IntArray2.full p n m rows)"
    for i n p m rows d
    using rules.IntArray2.missing_i_merge_to_full[where i=i and n=n and x=p and m=m
      and row="Znth i rows d" and rows=rows]
    by (simp add: Array2Lib_Operations_Internal.row_addr_def StoreIntAsElement_Internal.sizeA_def
        Positional.replace_Znth_Znth c_layout_operations_Internal.sizeof_int)
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def c_layout_operations_Internal.sizeof_int
    apply (intro allI impI)
    subgoal premises H for sw sm sn si sp rows d h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def by (auto split: if_splits)
      have width: "sw = sm"
        using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def by (auto split: if_splits)
      obtain e a ab b where
          eu: "FunAssertion.SL.is_unit e"
          and am: "a \<in> IntArray2.missing_i sp si 0 sn sm rows"
          and br: "b \<in> IntArray.full
            (sp + si*sm*4) sm (Znth si rows d)"
          and ea: "FunAssertion.SL.join e a ab"
          and ab: "FunAssertion.SL.join ab b h"
        using H
        unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
        by (auto simp: width algebra_simps)
      have eq: "a = ab"
        by (rule FunAssertion.SL.unit_spec[OF eu
              FunAssertion.SL.join_comm[OF ea]])
      have ba: "FunAssertion.SL.join b a h"
        using FunAssertion.SL.join_comm[OF ab] eq by simp
      have hf: "h \<in> IntArray2.full sp sn sm rows"
        using merge[OF lo hi] ba br am
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
        by blast
      obtain u where uu: "FunAssertion.SL.is_unit u"
          and hu: "FunAssertion.SL.join h u h"
        using FunAssertion.SL.unit_join[rule_format, of h] by blast
      have uh: "FunAssertion.SL.join u h h"
        by (rule FunAssertion.SL.join_comm[OF hu])
      have prefix: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (IntArray2.full sp sn sm rows)"
        using uh uu hf unfolding DerivedNamesSig.sepcon_def by blast
      have identity: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (Collect FunAssertion.SL.is_unit)"
      proof (unfold DerivedNamesSig.wand_def, clarsimp)
        fix e r
        assume j: "FunAssertion.SL.join u e r"
          and e: "FunAssertion.SL.is_unit e"
        have "u = r" by (rule FunAssertion.SL.unit_spec[OF e j])
        then show "FunAssertion.SL.is_unit r" using uu by simp
      qed
      show ?thesis
        using prefix identity hu
        by (auto simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
          DerivedNamesSig.emp_def DerivedNamesSig.sepcon_def)
    qed
    done
qed

lemma proof_of_array2_strategy9 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy9"
  proof -
  have merge: "0 \<le> i \<Longrightarrow> i < n \<Longrightarrow>
      DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.full (p + i*m*4) m (Znth i rows d))
          (IntArray2.missing_i p i 0 n m rows)) (IntArray2.full p n m rows)"
    for i n p m rows d
    using rules.IntArray2.missing_i_merge_to_full[where i=i and n=n and x=p and m=m
      and row="Znth i rows d" and rows=rows]
    by (simp add: Array2Lib_Operations_Internal.row_addr_def StoreIntAsElement_Internal.sizeA_def
        Positional.replace_Znth_Znth c_layout_operations_Internal.sizeof_int)
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def c_layout_operations_Internal.sizeof_int
    apply (intro allI impI)
    subgoal premises H for si sn sm sp rows d h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        using H unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def by (auto split: if_splits)
      obtain e a ab b where
          eu: "FunAssertion.SL.is_unit e"
          and am: "a \<in> IntArray2.missing_i sp si 0 sn sm rows"
          and br: "b \<in> IntArray.full
            (sp + si*sm*4) sm (Znth si rows d)"
          and ea: "FunAssertion.SL.join e a ab"
          and ab: "FunAssertion.SL.join ab b h"
        using H
        unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
        by auto
      have eq: "a = ab"
        by (rule FunAssertion.SL.unit_spec[OF eu
              FunAssertion.SL.join_comm[OF ea]])
      have ba: "FunAssertion.SL.join b a h"
        using FunAssertion.SL.join_comm[OF ab] eq by simp
      have hf: "h \<in> IntArray2.full sp sn sm rows"
        using merge[OF lo hi] ba br am
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
        by blast
      obtain u where uu: "FunAssertion.SL.is_unit u"
          and hu: "FunAssertion.SL.join h u h"
        using FunAssertion.SL.unit_join[rule_format, of h] by blast
      have uh: "FunAssertion.SL.join u h h"
        by (rule FunAssertion.SL.join_comm[OF hu])
      have prefix: "h \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (IntArray2.full sp sn sm rows)"
        using uh uu hf unfolding DerivedNamesSig.sepcon_def by blast
      have identity: "u \<in> DerivedNamesSig.wand FunAssertion.SL.join
          (Collect FunAssertion.SL.is_unit) (Collect FunAssertion.SL.is_unit)"
      proof (unfold DerivedNamesSig.wand_def, clarsimp)
        fix e r
        assume j: "FunAssertion.SL.join u e r"
          and e: "FunAssertion.SL.is_unit e"
        have "u = r" by (rule FunAssertion.SL.unit_spec[OF e j])
        then show "FunAssertion.SL.is_unit r" using uu by simp
      qed
      show ?thesis
        using prefix identity hu
        by (auto simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
          DerivedNamesSig.emp_def DerivedNamesSig.sepcon_def)
    qed
    done
qed

lemma proof_of_array2_strategy10 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy10"
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    note merge = rules.IntArray2.missing_i_merge_to_full
      [where i=si and n=sn and x=sp and m=sm and row=srow and rows=srows]
    note framed = merge_frame__matrix_ramification[OF merge
      [unfolded DerivedNamesSig.derivable1_def, folded subset_iff]]
    show ?thesis
      using framed
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: emp_sep__matrix_ramification Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_int mult_ac)
  qed
  done

lemma proof_of_array2_strategy11 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy11"
  apply (intro allI)
  subgoal for sw sm sn si srows sp srow
  proof -
    note merge = rules.IntArray2.missing_i_merge_to_full
      [where i=si and n=sn and x=sp and m=sm and row=srow and rows=srows]
    note framed = merge_frame__matrix_ramification[OF merge
      [unfolded DerivedNamesSig.derivable1_def, folded subset_iff]]
    show ?thesis
      using framed
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: emp_sep__matrix_ramification Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_int mult_ac)
  qed
  done

lemma proof_of_array2_strategy12 [array2_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_strategy12"
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    note merge = rules.IntArray2.missing_i_merge_to_full
      [where i=si and n=sn and x=sp and m=sm and row=srow and rows=srows]
    note framed = merge_frame__matrix_ramification[OF merge
      [unfolded DerivedNamesSig.derivable1_def, folded subset_iff]]
    show ?thesis
      using framed
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: emp_sep__matrix_ramification Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_int mult_ac)
  qed
  done

end

end
