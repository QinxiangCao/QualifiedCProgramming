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
      by (rule prefix_sum_bounds__plain_for[OF I B])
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
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_entail_wit_1_split_goal_1: "vc.arr_sum_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_entail_wit_1_split_goal_2: "vc.arr_sum_entail_wit_1_split_goal_2"
  by simp
*)

lemma proof_of_arr_sum_entail_wit_2_split_goal_1: "vc.arr_sum_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__plain_for)



lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_1: "vc.arr_sum_do_while_safety_wit_8_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_2: "vc.arr_sum_do_while_safety_wit_8_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_do_while_entail_wit_1_split_goal_1: "vc.arr_sum_do_while_entail_wit_1_split_goal_1"
  by (auto simp: sum_prefix_step__do_while_which)

lemma proof_of_arr_sum_do_while_entail_wit_2_split_goal_1: "vc.arr_sum_do_while_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal for l n
    by (cases l) (simp_all add: Positional.sublist_def Positional.Znth_def ListLib.sum_def)
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_do_while_entail_wit_2_split_goal_2: "vc.arr_sum_do_while_entail_wit_2_split_goal_2"
  by simp
*)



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
      by (rule prefix_sum_bounds__plain_for[OF I B])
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
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_for_entail_wit_1_split_goal_1: "vc.arr_sum_for_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_for_entail_wit_1_split_goal_2: "vc.arr_sum_for_entail_wit_1_split_goal_2"
  by simp
*)

lemma proof_of_arr_sum_for_entail_wit_2_split_goal_1: "vc.arr_sum_for_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__plain_for)



lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1: "vc.arr_sum_which_implies_safety_wit_3_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2: "vc.arr_sum_which_implies_safety_wit_3_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1: "vc.arr_sum_which_implies_entail_wit_1_split_goal_1"
  by (simp add:  Positional.sublist_def ListLib.sum_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_which_implies_entail_wit_1_split_goal_2: "vc.arr_sum_which_implies_entail_wit_1_split_goal_2"
  by simp
*)

lemma proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1: "vc.arr_sum_which_implies_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__do_while_which)



lemma proof_of_arr_sum_update_safety_wit_3_split_goal_1: "vc.arr_sum_update_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a l1 i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have C: "Znth i l1 0 = Znth i l 0" using H I by (blast 6)
    have U: "ret + Znth i l1 0 \<le> INT_MAX"
      using S E C by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_update_safety_wit_3_split_goal_2: "vc.arr_sum_update_safety_wit_3_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a l1 i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have C: "Znth i l1 0 = Znth i l 0" using H I by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l1 0"
      using S E C by linarith
    show ?thesis using U by simp
  qed
  done













lemma proof_of_arr_sum_update_entail_wit_2_split_goal_1: "vc.arr_sum_update_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix l n l1 i ret
  assume il: "i < n" and np: "0 < n" and n100: "n < 100"
    and iz: "0 \<le> i" and ine: "i \<le> n"
    and nl: "n = Zlength l" and nl1: "n = Zlength l1"
    and bounds: "\<forall>j. 0 \<le> j \<and> j < n \<longrightarrow> 0 \<le> Znth j l 0 \<and> Znth j l 0 < 100"
    and zeros: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k l1 0 = 0"
    and tail: "\<forall>k. i \<le> k \<and> k < n \<longrightarrow> Znth k l1 0 = Znth k l 0"
    and ret: "ret = ListLib.sum (Positional.sublist 0 i l)"
  have at: "Znth i l1 0 = Znth i l 0" using tail il by (blast 6)
  have step: "ListLib.sum (Positional.sublist 0 (i+1) l) = ListLib.sum (Positional.sublist 0 i l) + Znth i l 0"
    by (rule prefix_step__update_pointer[OF iz]) 
  show "ret + Znth i l1 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
    using ret at step by simp
qed

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_2: "vc.arr_sum_update_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n xs i ret k
  proof -
    have B: "i \<le> k \<and> k < n" using H(12) by linarith
    have U: "Znth k (replace_Znth i 0 xs) 0 = Znth k xs 0"
      by (rule Znth_replace_Znth_Diff; use H(1,4,7,12) in linarith)
    show ?thesis using U H(10)[THEN spec, THEN mp, OF B] by simp
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_3: "vc.arr_sum_update_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for l n xs i ret k
  proof (cases "i = k")
    case True
    have same: "Znth i (replace_Znth i 0 xs) 0 = 0"
      by (rule Znth_replace_Znth_Same; use H(1,4,7) in linarith)
    show ?thesis using same True by simp
  next
    case False
    have B: "0 \<le> k \<and> k < i" using H(12) False by linarith
    have U: "Znth k (replace_Znth i 0 xs) 0 = Znth k xs 0"
      by (rule Znth_replace_Znth_Diff; use H(1,4,7,12) B in linarith)
    show ?thesis using U H(9)[THEN spec, THEN mp, OF B] by simp
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_4: "vc.arr_sum_update_entail_wit_2_split_goal_4"
  by (simp add: replace_Znth_def replace_nth_def Zlength_def)

lemma proof_of_arr_sum_update_return_wit_1_split_goal_1: "vc.arr_sum_update_return_wit_1_split_goal_1"
  by fastforce

lemma proof_of_arr_sum_update_return_wit_1_split_goal_2: "vc.arr_sum_update_return_wit_1_split_goal_2"
  by (metis dual_order.antisym prefix_full__update_pointer)

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_1: "vc.arr_sum_pointer_safety_wit_4_split_goal_1"
  unfolding selected_size_int
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "ret + Znth i l 0 \<le> INT_MAX"
      using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_2: "vc.arr_sum_pointer_safety_wit_4_split_goal_2"
  unfolding selected_size_int
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by (blast 6)
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by (blast 6)
    have U: "INT_MIN \<le> ret + Znth i l 0"
      using S E by linarith
    show ?thesis using U by simp
  qed
  done







(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1: "vc.arr_sum_pointer_entail_wit_2_split_goal_1"
  unfolding selected_size_int
  by blast
*)

lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1: "vc.arr_sum_pointer_entail_wit_2_split_goal_1"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof
    assume E: "endp = a + i * (4::int)"
    have Z: "zquot (endp - (a + i * (4::int)))
        ((4::int)) = 0"
      using E by (simp add: zquot_def)
    show False using H(1) Z by contradiction
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_2: "vc.arr_sum_pointer_entail_wit_2_split_goal_2"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have N: "i \<noteq> n"
    proof
      assume E: "i = n"
      have "zquot (endp - (a + i * (4::int)))
          ((4::int)) = 0"
        using H(8) E by (simp add: zquot_def)
      with H(1) show False by contradiction
    qed
    show ?thesis using H(5) N by linarith
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_1: "vc.arr_sum_pointer_entail_wit_3_split_goal_1"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
    using prefix_step__update_pointer[OF H(3), of l] H(9) by linarith
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_2: "vc.arr_sum_pointer_entail_wit_3_split_goal_2"
  by blast
*)

lemma proof_of_arr_sum_pointer_return_wit_1_split_goal_1: "vc.arr_sum_pointer_return_wit_1_split_goal_1"
  unfolding selected_size_int
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have Q: "zquot ((a+n*4)-(a+i*4)) 4=0" using H(1,8)
      by (simp add: CArch.Arch32.ptr_size_def)
    have I: "i=n" by (rule quotient_exit__update_pointer[OF H(4,5) Q])
    show ?thesis using H(7,9) I
      by (simp add: Zlength_def Positional.sublist_def)
  qed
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
  subgoal premises H for arg0 arg1
  proof -
    note S0 = proof_of_arr_sum_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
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
    have I: "i=n" using H(1,5) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(7)
        by (simp only: I LEN[symmetric] prefix_full__plain_for)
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
    using proof_of_arr_sum_do_while_safety_wit_8_split_goal_1[rule_format (no_asm), OF H]
      proof_of_arr_sum_do_while_safety_wit_8_split_goal_2[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_arr_sum_do_while_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using proof_of_arr_sum_do_while_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_arr_sum_do_while_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1
  proof -
    note S0 = proof_of_arr_sum_do_while_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_arr_sum_do_while_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(7)
        by (simp only: H(1) LEN[symmetric] prefix_full__do_while_which)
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
  subgoal premises H for arg0 arg1
  proof -
    note S0 = proof_of_arr_sum_for_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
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
    have I: "i=n" using H(1,5) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(7)
        by (simp only: I LEN[symmetric] prefix_full__plain_for)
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
    using proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1[rule_format (no_asm), OF H]
      proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1
  proof -
    note S0 = proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (blast 6)
  done

lemma proof_of_arr_sum_which_implies_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l n a i ret
  proof -
    have I: "i=n" using H(1,5) by linarith
    have L: "DerivedNamesSig.derivable1 (IntArray.full a n l) (DerivedNamesSig.coq_prop (Zlength l=n))"
      by (rule IntArray.full_Zlength)
    have P: "\<And>h. h \<in> IntArray.full a n l \<Longrightarrow> ret=ListLib.sum l"
    proof -
      fix h assume M: "h \<in> IntArray.full a n l"
      have LEN: "Zlength l=n" using L M
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (blast 6)
      show "ret=ListLib.sum l" using H(7)
        by (simp only: I LEN[symmetric] prefix_full__do_while_which)
    qed
    show ?thesis using P
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_arr_sum_update_safety_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_update_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a l1 i ret
    using proof_of_arr_sum_update_safety_wit_3_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=l1], THEN spec[where x=i], THEN spec[where x=ret]]
      proof_of_arr_sum_update_safety_wit_3_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=l1], THEN spec[where x=i], THEN spec[where x=ret]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  done

lemma proof_of_arr_sum_update_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l n a
    using IntArray.full_Zlength[of a n l]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto simp: Positional.sublist_def ListLib.sum_def intro!: exI[where x=l])
  done

lemma proof_of_arr_sum_update_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_update_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_arr_sum_update_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)]]
    note S1 = proof_of_arr_sum_update_entail_wit_2_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)]]
    note S2 = proof_of_arr_sum_update_entail_wit_2_split_goal_3[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)]]
    note S3 = proof_of_arr_sum_update_entail_wit_2_split_goal_4[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)]]
    show ?thesis using S0 S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_arr_sum_update_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_update_return_wit_1"
  proof -
  note one = proof_of_arr_sum_update_return_wit_1_split_goal_1
  note two = proof_of_arr_sum_update_return_wit_1_split_goal_2
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l n l1 i ret
    proof -
    have P: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k l1 0 = 0"
    proof -
      note inst = one[THEN spec[where x=l], THEN spec[where x=n],
        THEN spec[where x=l1], THEN spec[where x=i], THEN spec[where x=ret]]
      note inst = mp[OF inst H(1)]
      note inst = mp[OF inst H(2)]
      note inst = mp[OF inst H(3)]
      note inst = mp[OF inst H(4)]
      note inst = mp[OF inst H(5)]
      note inst = mp[OF inst H(6)]
      note inst = mp[OF inst H(7)]
      note inst = mp[OF inst H(8)]
      note inst = mp[OF inst H(9)]
      note inst = mp[OF inst H(10)]
      note inst = mp[OF inst H(11)]
      show ?thesis by (rule inst)
    qed
    have Q: "ret = ListLib.sum l"
      by (rule two[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)])
    show ?thesis by (rule pure_frame_2__update_pointer[OF P Q])
    qed
    done
qed

lemma proof_of_arr_sum_pointer_safety_wit_4 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_safety_wit_4"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
    using proof_of_arr_sum_pointer_safety_wit_4_split_goal_1[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=endp], THEN spec[where x=ret]]
      proof_of_arr_sum_pointer_safety_wit_4_split_goal_2[unfolded selected_size_int, THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=endp], THEN spec[where x=ret]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  done

lemma proof_of_arr_sum_pointer_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_1"
  unfolding selected_size_int
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l n a
    using IntArray.full_Zlength[of a n l]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto simp: Positional.sublist_def ListLib.sum_def)
  done

lemma proof_of_arr_sum_pointer_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_2"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5
  proof -
    note S0 = proof_of_arr_sum_pointer_entail_wit_2_split_goal_1[
      unfolded selected_size_int,
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    note S1 = proof_of_arr_sum_pointer_entail_wit_2_split_goal_2[
      unfolded selected_size_int,
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_3"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5
  proof -
    note S0 = proof_of_arr_sum_pointer_entail_wit_3_split_goal_1[
      unfolded selected_size_int,
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    show ?thesis using S0
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_arr_sum_pointer_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_return_wit_1"
  unfolding selected_size_int
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have P: "ret = ListLib.sum l"
      by (rule proof_of_arr_sum_pointer_return_wit_1_split_goal_1[unfolded selected_size_int, rule_format (no_asm), OF H])
    show ?thesis by (rule pure_frame_1__update_pointer[OF P])
  qed
  done

end

end
