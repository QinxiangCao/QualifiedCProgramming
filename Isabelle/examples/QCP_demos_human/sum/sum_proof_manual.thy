theory sum_proof_manual
  imports sum_goal sum_proof_auto

  sum_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sum_goal.sum_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("sum", "ListLib.sum")]\<close>

lemma selected_size_int:
  "sizeof_for_arch CArch.Arch32.ptr_size SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance FET_int = 4"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_arr_sum_safety_wit_3_split_goal_1: "vc.arr_sum_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_safety_wit_3_split_goal_2: "vc.arr_sum_safety_wit_3_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_entail_wit_1_split_goal_1: "vc.arr_sum_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

lemma proof_of_arr_sum_entail_wit_2_split_goal_1: "vc.arr_sum_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__plain_loops)



lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_1: "vc.arr_sum_do_while_safety_wit_8_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_2: "vc.arr_sum_do_while_safety_wit_8_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_do_while_entail_wit_1_split_goal_1: "vc.arr_sum_do_while_entail_wit_1_split_goal_1"
  by (auto simp: sum_prefix_step__plain_loops)

lemma proof_of_arr_sum_do_while_entail_wit_2_split_goal_1: "vc.arr_sum_do_while_entail_wit_2_split_goal_1"
  using sum_prefix_step__plain_loops[of 0]
  by (simp add: Positional.sublist_def ListLib.sum_def)



lemma proof_of_arr_sum_for_safety_wit_3_split_goal_1: "vc.arr_sum_for_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_for_safety_wit_3_split_goal_2: "vc.arr_sum_for_safety_wit_3_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_loops[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_for_entail_wit_1_split_goal_1: "vc.arr_sum_for_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

lemma proof_of_arr_sum_for_entail_wit_2_split_goal_1: "vc.arr_sum_for_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__plain_loops)



lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1: "vc.arr_sum_which_implies_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
    ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
    by (rule prefix_bounds__which_pointer[OF H(2) H(3)]) (use H(7) in auto)
  have B: "0 \<le> ret \<and> ret \<le> 100*i"
    using S H(4) by simp
  have C: "Znth i l 0 < 100" using H(1,2,7) by auto
  have U: "ret + Znth i l 0 \<le> INT_MAX" using H(1,6) B C by linarith
  show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2: "vc.arr_sum_which_implies_safety_wit_3_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
  have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
    ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
    by (rule prefix_bounds__which_pointer[OF H(2) H(3)]) (use H(7) in auto)
  have B: "0 \<le> ret" using S H(4) by simp
  have C: "0 \<le> Znth i l 0" using H(1,2,7) by auto
  have U: "INT_MIN \<le> ret + Znth i l 0" using B C by linarith
  show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1: "vc.arr_sum_which_implies_entail_wit_1_split_goal_1"
  by (simp add: ListLib.sum_def Positional.sublist_def)

lemma proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1: "vc.arr_sum_which_implies_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using prefix_step__which_pointer[OF H(1), of l] H(6) by linarith
  done



lemma proof_of_arr_sum_which_implies_which_implies_wit_2_split_goal_spatial: "vc.arr_sum_which_implies_which_implies_wit_2_split_goal_spatial"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n i a
    using IntArray.missing_i_merge_to_full[OF H(3,4), of a "Znth i l 0" l]
    by (simp add: Positional.replace_Znth_Znth)
  done

lemma proof_of_arr_sum_update_safety_wit_3_split_goal_1: "vc.arr_sum_update_safety_wit_3_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
      ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
      by (rule prefix_bounds__update[OF H(2) H(3)]) (use H(8) in auto)
    have B: "ret \<le> 100*i" using S H(5) by simp
    have C: "Znth i l 0 < 100" using H(1,2,8) by auto
    note E = update_read__update[OF H(2) H(1) H(4)]
    have U: "ret + Znth i l 0 \<le> INT_MAX" using H(1,7) B C by linarith
    show ?thesis using U E by simp
  qed
  done

lemma proof_of_arr_sum_update_safety_wit_3_split_goal_2: "vc.arr_sum_update_safety_wit_3_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
      ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
      by (rule prefix_bounds__update[OF H(2) H(3)]) (use H(8) in auto)
    have B: "0 \<le> ret" using S H(5) by simp
    have C: "0 \<le> Znth i l 0" using H(1,2,8) by auto
    note E = update_read__update[OF H(2) H(1) H(4)]
    have U: "INT_MIN \<le> ret + Znth i l 0" using B C by linarith
    show ?thesis using U E by simp
  qed
  done







lemma proof_of_arr_sum_update_entail_wit_2_split_goal_1: "vc.arr_sum_update_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using prefix_step__update[OF H(2), of l]
      update_read__update[OF H(2) H(1) H(4)] H(5) by simp
  done

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_2: "vc.arr_sum_update_entail_wit_2_split_goal_2"
  by (intro allI impI; rule zeros_tail_step__update; assumption)

lemma proof_of_arr_sum_update_return_wit_1_split_goal_1: "vc.arr_sum_update_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    have "i = n" using H(1,3) by linarith
    with H(4,5) show ?thesis by (simp add: Positional.sublist_def)
  qed
  done

lemma proof_of_arr_sum_update_return_wit_1_split_goal_2: "vc.arr_sum_update_return_wit_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    have "i = n" using H(1,3) by linarith
    with H(4) show ?thesis by (simp add: Positional.sublist_def)
  qed
  done

lemma proof_of_arr_sum_update_which_implies_wit_1_split_goal_1: "vc.arr_sum_update_which_implies_wit_1_split_goal_1"
  by (intro allI impI; rule sym; rule zeros_tail_read__update; assumption)

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_1: "vc.arr_sum_pointer_safety_wit_4_split_goal_1"
  unfolding selected_size_int
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i < n" using H(1,4) by linarith
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
      ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
      by (rule prefix_bounds__which_pointer[OF H(3) H(4)]) (use H(8) in auto)
    have B: "ret \<le> 100*i" using S H(5) by simp
    have C: "Znth i l 0 < 100" using I H(3,8) by auto
    have U: "ret + Znth i l 0 \<le> INT_MAX" using I H(7) B C by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_2: "vc.arr_sum_pointer_safety_wit_4_split_goal_2"
  unfolding selected_size_int
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i < n" using H(1,4) by linarith
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) \<and>
      ListLib.sum (Positional.sublist 0 i l) \<le> 100*i"
      by (rule prefix_bounds__which_pointer[OF H(3) H(4)]) (use H(8) in auto)
    have B: "0 \<le> ret" using S H(5) by simp
    have C: "0 \<le> Znth i l 0" using I H(3,8) by auto
    have U: "INT_MIN \<le> ret + Znth i l 0" using B C by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_1_split_goal_1: "vc.arr_sum_pointer_entail_wit_1_split_goal_1"
  by (simp add: ListLib.sum_def Positional.sublist_def)

lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1: "vc.arr_sum_pointer_entail_wit_2_split_goal_1"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof
    assume E: "i = n"
    show False using H(1) by (simp add: E zquot_def)
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_1: "vc.arr_sum_pointer_entail_wit_3_split_goal_1"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i ret
    using prefix_step__which_pointer[OF H(3), of l] H(5) by linarith
  done



lemma proof_of_arr_sum_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note U = proof_of_arr_sum_safety_wit_3_split_goal_1
      [rule_format (no_asm), OF H]
    note L = proof_of_arr_sum_safety_wit_3_split_goal_2
      [rule_format (no_asm), OF H]
    show ?thesis using U L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note S = proof_of_arr_sum_entail_wit_2_split_goal_1
      [rule_format (no_asm), OF H]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i=n" using H(1,3) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(4)
        by (simp only: I LEN[symmetric] prefix_full__plain_loops)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_do_while_safety_wit_8 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_safety_wit_8"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note U = proof_of_arr_sum_do_while_safety_wit_8_split_goal_1
      [rule_format (no_asm), OF H]
    note L = proof_of_arr_sum_do_while_safety_wit_8_split_goal_2
      [rule_format (no_asm), OF H]
    show ?thesis using U L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_do_while_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note S = proof_of_arr_sum_do_while_entail_wit_1_split_goal_1
      [rule_format (no_asm), OF H]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_do_while_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 + Znth 0 l 0 = ListLib.sum (Positional.sublist 0 (0 + 1) l)"
      by (rule proof_of_arr_sum_do_while_entail_wit_2_split_goal_1
        [rule_format (no_asm), OF H])
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_do_while_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i=n" using H(1,3) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(4)
        by (simp only: I LEN[symmetric] prefix_full__plain_loops)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_for_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_for_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note U = proof_of_arr_sum_for_safety_wit_3_split_goal_1
      [rule_format (no_asm), OF H]
    note L = proof_of_arr_sum_for_safety_wit_3_split_goal_2
      [rule_format (no_asm), OF H]
    show ?thesis using U L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_for_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_for_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_for_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_for_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_for_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note S = proof_of_arr_sum_for_entail_wit_2_split_goal_1
      [rule_format (no_asm), OF H]
    show ?thesis using S
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by (blast 6)
  qed
  done

lemma proof_of_arr_sum_for_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_for_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i=n" using H(1,3) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(4)
        by (simp only: I LEN[symmetric] prefix_full__plain_loops)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note S0 = proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1
      [THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    note S1 = proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2
      [THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    show ?thesis using S0 S1 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    note S0 = proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1
      [THEN spec[where x=l], THEN spec[where x=n]]
    show ?thesis using S0 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note S0 = proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1
      [THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=i], THEN spec[where x=ret]]
    show ?thesis using S0 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i=n" using H(1,3) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(4)
        by (simp only: I LEN[symmetric] prefix_full__which_pointer)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_which_implies_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_which_implies_wit_2"
  unfolding selected_size_int
  apply (rule disjI2)
  using proof_of_arr_sum_which_implies_which_implies_wit_2_split_goal_spatial[unfolded selected_size_int]
  by assumption

lemma proof_of_arr_sum_update_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note U = proof_of_arr_sum_update_safety_wit_3_split_goal_1[rule_format (no_asm), OF H]
    note D = proof_of_arr_sum_update_safety_wit_3_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using U D H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a
  proof -
    note L = IntArray.full_Zlength[where x=a and n=n and xs=l]
    show ?thesis using H L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def
      by (auto simp: ListLib.zeros_def ListLib.sum_def Positional.sublist_def)
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_update_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note A = proof_of_arr_sum_update_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]
    note B = proof_of_arr_sum_update_entail_wit_2_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_update_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
  proof -
    note A = proof_of_arr_sum_update_return_wit_1_split_goal_1[rule_format (no_asm), OF H]
    note B = proof_of_arr_sum_update_return_wit_1_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using A B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_update_which_implies_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_which_implies_wit_1"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i
  proof -
    note A = proof_of_arr_sum_update_which_implies_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_pointer_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_4"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note S0 = proof_of_arr_sum_pointer_safety_wit_4_split_goal_1[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    note S1 = proof_of_arr_sum_pointer_safety_wit_4_split_goal_2[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    show ?thesis using S0 S1 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    note S0 = proof_of_arr_sum_pointer_entail_wit_1_split_goal_1
      [THEN spec[where x=l], THEN spec[where x=n]]
    show ?thesis using S0 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_2"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note S0 = proof_of_arr_sum_pointer_entail_wit_2_split_goal_1[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    show ?thesis using S0 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_3"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    note S0 = proof_of_arr_sum_pointer_entail_wit_3_split_goal_1[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=ret]]
    show ?thesis using S0 H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_arr_sum_pointer_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_return_wit_1"
  unfolding selected_size_int
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have Q: "zquot ((a+n*4)-(a+i*4)) 4=0" using H(1)
      by simp
    have I: "i=n" by (rule quotient_exit__which_pointer[OF H(2,3) Q])
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(4)
        by (simp only: I LEN[symmetric] prefix_full__which_pointer)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

end

end
