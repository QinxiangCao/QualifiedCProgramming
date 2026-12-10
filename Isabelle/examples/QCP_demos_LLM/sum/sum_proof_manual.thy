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

abbreviation sizeof_front_end_type :: "front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type \<equiv> c_layout_operations_Internal.sizeof_front_end_type
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type CArch.Arch32.ptr_size"

local_setup \<open>Printer_External_Syntax.bind [("sum", "ListLib.sum")]\<close>

lemma proof_of_arr_sum_safety_wit_3_split_goal_1: "vc.arr_sum_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_entail_wit_1_split_goal_1: "vc.arr_sum_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_entail_wit_1_split_goal_2__named_migration: "(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))))"
  by simp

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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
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

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_do_while_entail_wit_2_split_goal_2__named_migration: "(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))))"
  by simp



lemma proof_of_arr_sum_for_safety_wit_3_split_goal_1: "vc.arr_sum_for_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__plain_for[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_for_entail_wit_1_split_goal_1: "vc.arr_sum_for_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def ListLib.sum_def)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_for_entail_wit_1_split_goal_2__named_migration: "(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))))"
  by simp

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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__do_while_which[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have U: "INT_MIN \<le> ret + Znth i l 0" using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1: "vc.arr_sum_which_implies_entail_wit_1_split_goal_1"
  by (simp add:  Positional.sublist_def ListLib.sum_def)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_which_implies_entail_wit_1_split_goal_2__named_migration: "(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))))"
  by simp

lemma proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1: "vc.arr_sum_which_implies_entail_wit_2_split_goal_1"
  by (auto simp: sum_prefix_step__do_while_which)



lemma proof_of_arr_sum_update_safety_wit_3_split_goal_1: "vc.arr_sum_update_safety_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a l1 i ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have C: "Znth i l1 0 = Znth i l 0" using H I by blast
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
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have C: "Znth i l1 0 = Znth i l 0" using H I by blast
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
  have at: "Znth i l1 0 = Znth i l 0" using tail il by blast
  have step: "ListLib.sum (Positional.sublist 0 (i+1) l) = ListLib.sum (Positional.sublist 0 i l) + Znth i l 0"
    by (rule prefix_step__update_pointer[OF iz]) 
  show "ret + Znth i l1 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
    using ret at step by simp
qed

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_4: "vc.arr_sum_update_entail_wit_2_split_goal_4"
  by (simp add: replace_Znth_def replace_nth_def Zlength_def)

lemma proof_of_arr_sum_update_return_wit_1_split_goal_1: "vc.arr_sum_update_return_wit_1_split_goal_1"
  by fastforce

lemma proof_of_arr_sum_update_return_wit_1_split_goal_2: "vc.arr_sum_update_return_wit_1_split_goal_2"
  by (metis dual_order.antisym prefix_full__update_pointer)

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_1: "vc.arr_sum_pointer_safety_wit_4_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have U: "ret + Znth i l 0 \<le> INT_MAX"
      using S E by linarith
    show ?thesis using U by simp
  qed
  done

lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_2: "vc.arr_sum_pointer_safety_wit_4_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret m
  proof -
    have I: "0 \<le> i" "i < n" "n < 100" using H by linarith+
    have B: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> 0 \<le> Znth k l 0 \<and> Znth k l 0 < 100"
      using H by blast
    have S: "0 \<le> ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 \<and>
      ListLib.sum (Positional.sublist 0 i l) + Znth i l 0 < 10000"
      by (rule prefix_sum_bounds__update_pointer[OF I B])
    have E: "ret = ListLib.sum (Positional.sublist 0 i l)" using H by blast
    have U: "INT_MIN \<le> ret + Znth i l 0"
      using S E by linarith
    show ?thesis using U by simp
  qed
  done







(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_pointer_entail_wit_2_split_goal_1__named_migration: "(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (ret::int) (endp::int) (i::int).
      ((((endp - (a_pre + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100))))))"
  by blast

lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1: "vc.arr_sum_pointer_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof
    assume E: "endp = a + i * CNotation.fixed32.sizeof_front_end_type FET_int"
    have Z: "zquot (endp - (a + i * CNotation.fixed32.sizeof_front_end_type FET_int))
        (CNotation.fixed32.sizeof_front_end_type FET_int) = 0"
      using E by (simp add: zquot_def)
    show False using H(1) Z by contradiction
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_2: "vc.arr_sum_pointer_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have N: "i \<noteq> n"
    proof
      assume E: "i = n"
      have "zquot (endp - (a + i * CNotation.fixed32.sizeof_front_end_type FET_int))
          (CNotation.fixed32.sizeof_front_end_type FET_int) = 0"
        using H(8) E by (simp add: zquot_def)
      with H(1) show False by contradiction
    qed
    show ?thesis using H(5) N by linarith
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_1: "vc.arr_sum_pointer_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
    using prefix_step__update_pointer[OF H(3), of l] H(9) by linarith
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_pointer_entail_wit_3_split_goal_2__named_migration: "(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (i_2::int) (endp::int) (ret::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 < n_pre) \<longrightarrow>
      (endp ~= (a_pre + (i_2 * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i_2 l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))))"
  by blast

lemma proof_of_arr_sum_pointer_return_wit_1_split_goal_1: "vc.arr_sum_pointer_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have Q: "zquot ((a+n*4)-(a+i*4)) 4=0" using H(1,8)
      by (simp add: c_layout_operations_Internal.sizeof_front_end_type_def)
    have I: "i=n" by (rule quotient_exit__update_pointer[OF H(4,5) Q])
    show ?thesis using H(7,9) I
      by (simp add: Zlength_def Positional.sublist_def)
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_2: "vc.arr_sum_update_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n l1 i ret k
  proof -
    have K: "i + 1 \<le> k" "k < n" using H(12) by auto
    have D: "Znth k (replace_Znth i 0 l1) 0 = Znth k l1 0"
      by (rule Znth_replace_Znth_Diff) (use H(1,4,7) K in linarith)+
    show ?thesis using D H(10) K by auto
  qed
  done

lemma proof_of_arr_sum_update_entail_wit_2_split_goal_3: "vc.arr_sum_update_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for l n l1 i ret k
  proof (cases "k = i")
    case True
    have "Znth i (replace_Znth i 0 l1) 0 = 0"
      by (rule Znth_replace_Znth_Same) (use H(1,4,7) in linarith)+
    then show ?thesis using True by simp
  next
    case False
    have K: "0 \<le> k" "k < i" using H(12) False by auto
    have D: "Znth k (replace_Znth i 0 l1) 0 = Znth k l1 0"
      by (rule Znth_replace_Znth_Diff) (use H(1,4,7) K False in linarith)+
    show ?thesis using D H(9) K by auto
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

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_entail_wit_1__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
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
    by blast
  done

lemma proof_of_arr_sum_do_while_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_do_while_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using proof_of_arr_sum_do_while_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_do_while_entail_wit_2__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (0 + 1))\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 + Znth 0 l 0 = ListLib.sum (Positional.sublist 0 (0 + 1) l)"
      by (rule proof_of_arr_sum_do_while_entail_wit_2_split_goal_1
        [rule_format (no_asm), OF H])
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_do_while_entail_wit_2_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_do_while_entail_wit_2_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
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

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_for_entail_wit_1__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_for_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_for_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_for_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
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
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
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
    by blast
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_which_implies_entail_wit_1__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_which_implies_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n
  proof -
    have S: "0 = ListLib.sum (Positional.sublist 0 0 l)"
      by (rule proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1
        [rule_format (no_asm), OF H])
    have B: "\<forall>i. 0 \<le> i \<and> i < n \<longrightarrow> 0 \<le> Znth i l 0 \<and> Znth i l 0 < 100"
      using legacy_arr_sum_which_implies_entail_wit_1_split_goal_2__named_migration
        [rule_format (no_asm), OF H] by blast
    show ?thesis using S B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by blast
  qed
  done

lemma proof_of_arr_sum_which_implies_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_which_implies_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n i ret
    using proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by blast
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
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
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

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_update_entail_wit_1__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  EX l1::(int list).
  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((Znth k_2 l1 0) = (Znth k_2 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l1)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_2::int. (((0 <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((Znth k_2 l 0) = (Znth k_2 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l n a
    using IntArray.full_Zlength[of a n l]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto simp: Positional.sublist_def ListLib.sum_def intro!: exI[where x=l])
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

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_update_entail_wit_2__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (ret::int) (l1_2::(int list)) (i_2::int).
      ((i_2 < n_pre) \<longrightarrow>
      (0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 <= n_pre) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (n_pre = (Zlength l1_2)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i_2)) \<longrightarrow> ((Znth k l1_2 0) = 0))) \<longrightarrow>
      (\<forall> k_2::int. (((i_2 <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((Znth k_2 l1_2 0) = (Znth k_2 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i_2 l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre (replace_Znth i_2 (0::int) l1_2 :: (int list)))) |-- (  EX l1::(int list).
  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i_2 + 1))\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (i_2 + 1))) \<longrightarrow> ((Znth k l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_2::int. ((((i_2 + 1) <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((Znth k_2 l1 0) = (Znth k_2 l 0))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i_2 l1_2 0)) = (sum (sublist (0::int) (i_2 + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l1)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int) (ret::int) (l1_2::(int list)) (i_2::int).
      ((i_2 < n_pre) \<longrightarrow>
      (0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 <= n_pre) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (n_pre = (Zlength l1_2)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i_2)) \<longrightarrow> ((Znth k l1_2 0) = 0))) \<longrightarrow>
      (\<forall> k_2::int. (((i_2 <= k_2) & (k_2 < n_pre)) \<longrightarrow> ((Znth k_2 l1_2 0) = (Znth k_2 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i_2 l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i_2 l1_2 0)) = (sum (sublist (0::int) (i_2 + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength (replace_Znth i_2 (0::int) l1_2 :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"
  proof -
  note one = proof_of_arr_sum_update_entail_wit_2_split_goal_1
  note two = proof_of_arr_sum_update_entail_wit_2_split_goal_4
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l n ret l1 i
    proof -
    have P: "ret + Znth i l1 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
      by (rule one[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)])
    have Q: "n = Zlength (replace_Znth i 0 l1)"
      by (rule two[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)])
    show ?thesis by (rule pure_frame_2__update_pointer[OF P Q])
    qed
    done
qed

lemma proof_of_arr_sum_update_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_update_entail_wit_2"
  proof -
  note one = proof_of_arr_sum_update_entail_wit_2_split_goal_1
  note two = proof_of_arr_sum_update_entail_wit_2_split_goal_4
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l n l1 i ret
    proof -
    have P: "ret + Znth i l1 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
      by (rule one[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)])
    have Q: "n = Zlength (replace_Znth i 0 l1)"
      by (rule two[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11)])
    have T: "\<forall>k. i + 1 \<le> k \<and> k < n \<longrightarrow> Znth k (replace_Znth i 0 l1) 0 = Znth k l 0"
      using proof_of_arr_sum_update_entail_wit_2_split_goal_2[rule_format (no_asm), OF H] by blast
    have Z: "\<forall>k. 0 \<le> k \<and> k < i + 1 \<longrightarrow> Znth k (replace_Znth i 0 l1) 0 = 0"
      using proof_of_arr_sum_update_entail_wit_2_split_goal_3[rule_format (no_asm), OF H] by blast
    show ?thesis using P Q T Z
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
    qed
    done
qed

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
      note inst = proof_of_arr_sum_update_return_wit_1_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=l1], THEN spec[where x=i], THEN spec[where x=ret]]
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
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
    using proof_of_arr_sum_pointer_safety_wit_4_split_goal_1[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=endp], THEN spec[where x=ret]]
      proof_of_arr_sum_pointer_safety_wit_4_split_goal_2[THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=a], THEN spec[where x=i], THEN spec[where x=endp], THEN spec[where x=ret]] H
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_pointer_entail_wit_1__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((a_pre + (n_pre * sizeof(INT))) = (a_pre + (n_pre * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l n a
    using IntArray.full_Zlength[of a n l]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto simp: Positional.sublist_def ListLib.sum_def)
  done

lemma proof_of_arr_sum_pointer_entail_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal for l n a
    using IntArray.full_Zlength[of a n l]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto simp: Positional.sublist_def ListLib.sum_def)
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_pointer_entail_wit_2__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (ret::int) (endp::int) (i::int).
      ((((endp - (a_pre + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a_pre + (i * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a_pre + (n_pre * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (ret::int) (endp::int) (i::int).
      ((((endp - (a_pre + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> i_2::int. (((0 <= i_2) & (i_2 < n_pre)) \<longrightarrow> ((0 <= (Znth i_2 l 0)) & ((Znth i_2 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a_pre + (i * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(i < n_pre)\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a ret endp i
  proof -
    have P1: "\<forall>j. 0 \<le> j \<and> j < n \<longrightarrow> 0 \<le> Znth j l 0 \<and> Znth j l 0 < 100"
      apply (insert legacy_arr_sum_pointer_entail_wit_2_split_goal_1__named_migration)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=ret])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=i])
      using H by blast
    have P2: "endp \<noteq> a + i * CNotation.fixed32.sizeof_front_end_type FET_int"
      apply (insert proof_of_arr_sum_pointer_entail_wit_2_split_goal_1)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    have P3: "i < n"
      apply (insert proof_of_arr_sum_pointer_entail_wit_2_split_goal_2)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    show ?thesis by (rule pure_frame_3__update_pointer[OF P1 P2 P3])
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_2 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have P1: "\<forall>j. 0 \<le> j \<and> j < n \<longrightarrow> 0 \<le> Znth j l 0 \<and> Znth j l 0 < 100"
      apply (insert legacy_arr_sum_pointer_entail_wit_2_split_goal_1__named_migration)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=ret])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=i])
      using H by blast
    have P2: "endp \<noteq> a + i * CNotation.fixed32.sizeof_front_end_type FET_int"
      apply (insert proof_of_arr_sum_pointer_entail_wit_2_split_goal_1)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    have P3: "i < n"
      apply (insert proof_of_arr_sum_pointer_entail_wit_2_split_goal_2)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    show ?thesis by (rule pure_frame_2__update_pointer[OF P2 P3])
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_arr_sum_pointer_entail_wit_3__named_migration: "(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (i_2::int) (endp::int) (ret::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 < n_pre) \<longrightarrow>
      (endp ~= (a_pre + (i_2 * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i_2 l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a_pre n_pre l)) |-- (  \<lceil>(0 < n_pre)\<rceil>\<^sub>p &&
  \<lceil>(n_pre < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i_2 + 1))\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= n_pre)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n_pre = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a_pre + (n_pre * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i_2 l 0)) = (sum (sublist (0::int) (i_2 + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a_pre n_pre l)))))) \<or>
(
(\<forall> (l::(int list)) (n_pre::int) (a_pre::int) (i_2::int) (endp::int) (ret::int).
      ((0 < n_pre) \<longrightarrow>
      (n_pre < 100) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 < n_pre) \<longrightarrow>
      (endp ~= (a_pre + (i_2 * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_3::int. (((0 <= i_3) & (i_3 < n_pre)) \<longrightarrow> ((0 <= (Znth i_3 l 0)) & ((Znth i_3 l 0) < 100)))) \<longrightarrow>
      (n_pre = (Zlength l)) \<longrightarrow>
      (endp = (a_pre + (n_pre * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i_2 l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i_2 l 0)) = (sum (sublist (0::int) (i_2 + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100))))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have P1: "ret + Znth i l 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
      apply (insert proof_of_arr_sum_pointer_entail_wit_3_split_goal_1)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    have P2: "\<forall>j. 0 \<le> j \<and> j < n \<longrightarrow> 0 \<le> Znth j l 0 \<and> Znth j l 0 < 100"
      apply (insert legacy_arr_sum_pointer_entail_wit_3_split_goal_2__named_migration)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    show ?thesis by (rule pure_frame_2__update_pointer[OF P1 P2])
  qed
  done

lemma proof_of_arr_sum_pointer_entail_wit_3 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have P1: "ret + Znth i l 0 = ListLib.sum (Positional.sublist 0 (i+1) l)"
      apply (insert proof_of_arr_sum_pointer_entail_wit_3_split_goal_1)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    have P2: "\<forall>j. 0 \<le> j \<and> j < n \<longrightarrow> 0 \<le> Znth j l 0 \<and> Znth j l 0 < 100"
      apply (insert legacy_arr_sum_pointer_entail_wit_3_split_goal_2__named_migration)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    show ?thesis by (rule pure_frame_1__update_pointer[OF P1])
  qed
  done

lemma proof_of_arr_sum_pointer_return_wit_1 [sum_goal_vc_proofs]: "vc.arr_sum_pointer_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n a i endp ret
  proof -
    have P: "ret = ListLib.sum l"
      apply (insert proof_of_arr_sum_pointer_return_wit_1_split_goal_1)
      apply (drule spec[where x=l])
      apply (drule spec[where x=n])
      apply (drule spec[where x=a])
      apply (drule spec[where x=i])
      apply (drule spec[where x=endp])
      apply (drule spec[where x=ret])
      using H by blast
    show ?thesis by (rule pure_frame_1__update_pointer[OF P])
  qed
  done

end

end
