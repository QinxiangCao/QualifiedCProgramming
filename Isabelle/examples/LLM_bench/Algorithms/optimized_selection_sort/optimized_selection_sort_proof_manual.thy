theory optimized_selection_sort_proof_manual
  imports optimized_selection_sort_goal optimized_selection_sort_proof_auto

  optimized_selection_sort_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: optimized_selection_sort_goal.optimized_selection_sort_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_optimized_selection_sort_entail_wit_1_split_goal_1: "vc.optimized_selection_sort_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_optimized_selection_sort_entail_wit_1_split_goal_2: "vc.optimized_selection_sort_entail_wit_1_split_goal_2"
  unfolding Positional.sublist_def by simp

lemma proof_of_optimized_selection_sort_entail_wit_1_split_goal_3: "vc.optimized_selection_sort_entail_wit_1_split_goal_3"
  by simp

lemma proof_of_optimized_selection_sort_entail_wit_2_split_goal_1: "vc.optimized_selection_sort_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix input :: "int list" and n :: int and cur :: "int list" and i :: int
  assume B: "i+1<n" "0\<le>n" "n\<le>2147483647" "Zlength input=n"
    "Zlength cur=n" "0\<le>i" "i\<le>n" "i<2147483647" "mset input=mset cur"
    "ListLib.increasing (Positional.sublist 0 i cur)"
    "\<forall>p q. ((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n \<longrightarrow> Znth p cur 0\<le>Znth q cur 0"
  have LO: "0\<le>i \<and> i\<le>i" using B by simp
  have HI: "i<i+1 \<and> i+1\<le>Zlength cur" using B by linarith
  have F: "\<forall>index. i\<le>index \<and> index<i+1 \<longrightarrow> Znth i cur 0\<le>Znth index cur 0"
  proof (intro allI impI)
    fix index :: int
    assume I: "i\<le>index \<and> index<i+1"
    have "index=i" using I by linarith
    then show "Znth i cur 0 \<le> Znth index cur 0" by simp
  qed
  show "selection_minimum (Positional.sublist i (i+1) cur) (Znth i cur 0)"
    by (rule selection_minimum_index[OF LO HI, THEN iffD2, OF F])
qed

lemma proof_of_optimized_selection_sort_entail_wit_2_split_goal_2: "(\<forall> (input::(int list)) (n_pre::int) (i_2::int) (cur_2::(int list)).
      (((i_2 + 1) < n_pre) \<longrightarrow>
      (0 <= n_pre) \<longrightarrow>
      (n_pre <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n_pre) \<longrightarrow>
      ((Zlength cur_2) = n_pre) \<longrightarrow>
      (0 <= i_2) \<longrightarrow>
      (i_2 <= n_pre) \<longrightarrow>
      (i_2 < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur_2) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list))) \<longrightarrow>
      (\<forall> p_2::int. (\<forall> q_2::int. (((((0 <= p_2) & (p_2 < i_2)) & (i_2 <= q_2)) & (q_2 < n_pre)) \<longrightarrow> ((Znth p_2 cur_2 (0::int) :: int) <= (Znth q_2 cur_2 (0::int) :: int))))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i_2)) & (i_2 <= q)) & (q < n_pre)) \<longrightarrow> ((Znth p cur_2 (0::int) :: int) <= (Znth q cur_2 (0::int) :: int)))))))"
  by blast

lemma proof_of_optimized_selection_sort_entail_wit_3_1_split_goal_1: "vc.optimized_selection_sort_entail_wit_3_1_split_goal_1"
  by (intro allI impI; rule minimum_extend_new__selection; (assumption | linarith))

lemma proof_of_optimized_selection_sort_entail_wit_3_2_split_goal_1: "vc.optimized_selection_sort_entail_wit_3_2_split_goal_1"
  by (intro allI impI; rule minimum_extend_keep__selection; (assumption | linarith))

lemma proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_1: "vc.optimized_selection_sort_entail_wit_4_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    have J: "j=n" using P by linarith
    have B: "0\<le>i" "i<Zlength xs" "i<k" "k<Zlength xs" using P by linarith+
    have N: "Zlength xs=n" by (rule P(7))
    have INC: "increasing (sublist 0 i xs)" by (rule P(15))
    have PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume A: "0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs"
      have R: "((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n" using A N by linarith
      show "Znth p xs 0 \<le> Znth q xs 0" by (rule P(16)[rule_format, OF R])
    qed
    have L: "j=Zlength xs" using J N by linarith
    have MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth k xs 0)"
      using P(17) unfolding L by assumption
    note H = selection_swap_step__selection[OF B(1,3,4) INC PART MIN]
    show ?thesis using H N P(18) by (auto simp: Zlength_def conj_assoc)
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_2: "vc.optimized_selection_sort_entail_wit_4_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    have J: "j=n" using P by linarith
    have B: "0\<le>i" "i<Zlength xs" "i<k" "k<Zlength xs" using P by linarith+
    have N: "Zlength xs=n" by (rule P(7))
    have INC: "increasing (sublist 0 i xs)" by (rule P(15))
    have PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume A: "0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs"
      have R: "((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n" using A N by linarith
      show "Znth p xs 0 \<le> Znth q xs 0" by (rule P(16)[rule_format, OF R])
    qed
    have L: "j=Zlength xs" using J N by linarith
    have MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth k xs 0)"
      using P(17) unfolding L by assumption
    note H = selection_swap_step__selection[OF B(1,3,4) INC PART MIN]
    show ?thesis using H N by (auto simp: Zlength_def conj_assoc)
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_3: "vc.optimized_selection_sort_entail_wit_4_1_split_goal_3"
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    have J: "j=n" using P by linarith
    have B: "0\<le>i" "i<Zlength xs" "i<k" "k<Zlength xs" using P by linarith+
    have N: "Zlength xs=n" by (rule P(7))
    have INC: "increasing (sublist 0 i xs)" by (rule P(15))
    have PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume A: "0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs"
      have R: "((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n" using A N by linarith
      show "Znth p xs 0 \<le> Znth q xs 0" by (rule P(16)[rule_format, OF R])
    qed
    have L: "j=Zlength xs" using J N by linarith
    have MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth k xs 0)"
      using P(17) unfolding L by assumption
    note H = selection_swap_step__selection[OF B(1,3,4) INC PART MIN]
    have MS: "mset (replace_Znth k (Znth i xs 0) (replace_Znth i (Znth k xs 0) xs)) = mset xs"
      using H by blast
    show ?thesis using P(14) by (simp only: MS)
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_2_split_goal_1: "vc.optimized_selection_sort_entail_wit_4_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    have J: "j=n" using P by linarith
    have B: "0\<le>i" "i<Zlength xs" using P by linarith+
    have N: "Zlength xs=n" by (rule P(6))
    have INC: "increasing (sublist 0 i xs)" by (rule P(14))
    have PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume A: "0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs"
      have R: "((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n" using A N by linarith
      show "Znth p xs 0 \<le> Znth q xs 0" by (rule P(15)[rule_format, OF R])
    qed
    have L: "j=Zlength xs" using J N by linarith
    have MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth i xs 0)"
      using P(16) unfolding L P(1) by assumption
    note H = selection_stay_step__selection[OF B INC PART MIN]
    show ?thesis using H N P(17) by (auto simp: Zlength_def conj_assoc)
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_2_split_goal_2: "vc.optimized_selection_sort_entail_wit_4_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    have J: "j=n" using P by linarith
    have B: "0\<le>i" "i<Zlength xs" using P by linarith+
    have N: "Zlength xs=n" by (rule P(6))
    have INC: "increasing (sublist 0 i xs)" by (rule P(14))
    have PART: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs \<longrightarrow> Znth p xs 0 \<le> Znth q xs 0"
    proof (intro allI impI)
      fix p q assume A: "0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength xs"
      have R: "((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n" using A N by linarith
      show "Znth p xs 0 \<le> Znth q xs 0" by (rule P(15)[rule_format, OF R])
    qed
    have L: "j=Zlength xs" using J N by linarith
    have MIN: "selection_minimum (sublist i (Zlength xs) xs) (Znth i xs 0)"
      using P(16) unfolding L P(1) by assumption
    note H = selection_stay_step__selection[OF B INC PART MIN]
    show ?thesis using H P(1) by (blast)
  qed
  done

lemma proof_of_optimized_selection_sort_return_wit_1_split_goal_1: "vc.optimized_selection_sort_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for input n cur i
  proof -
    have CROSS: "\<forall>p q. 0\<le>p \<and> p<i \<and> i\<le>q \<and> q<Zlength cur \<longrightarrow> Znth p cur 0 \<le> Znth q cur 0"
      using H(11) H(5) by auto
    have INC: "ListLib.increasing cur"
      apply (rule indexed_full_order__selection[where i=i])
      using H(6) H(7) H(5) H(1) H(10) CROSS by auto
    show ?thesis using H(9) INC
      unfolding optimized_selection_sort_result_def by simp
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_1 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n
  proof -
  note S1 = proof_of_optimized_selection_sort_entail_wit_1_split_goal_1
    [THEN spec[where x=input], THEN spec[where x=n], rule_format, OF H]
  note S2 = proof_of_optimized_selection_sort_entail_wit_1_split_goal_2
    [THEN spec[where x=input], THEN spec[where x=n], rule_format, OF H]
  note S3 = proof_of_optimized_selection_sort_entail_wit_1_split_goal_3
    [THEN spec[where x=input], THEN spec[where x=n], rule_format, OF H]
  show ?thesis using S1 S2 S3
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_2 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n cur i
  proof -
  have S1: "selection_minimum (Positional.sublist i (i+1) cur) (Znth i cur 0)"
    using H proof_of_optimized_selection_sort_entail_wit_2_split_goal_1
    [THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=cur], THEN spec[where x=i]]
    by blast
  have S2: "\<forall>p q. ((0\<le>p \<and> p<i) \<and> i\<le>q) \<and> q<n \<longrightarrow> Znth p cur 0\<le>Znth q cur 0"
    using H proof_of_optimized_selection_sort_entail_wit_2_split_goal_2
    [THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=i], THEN spec[where x=cur]]
    by blast
  show ?thesis using S1 S2
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by auto
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_3_1 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n xs i k j
  proof -
    note S = proof_of_optimized_selection_sort_entail_wit_3_1_split_goal_1
    note S1 = spec[OF S, of input]
    note S2 = spec[OF S1, of n]
    note S3 = spec[OF S2, of xs]
    note S4 = spec[OF S3, of i]
    note S5 = spec[OF S4, of k]
    note S6 = spec[OF S5, of j]
    have P: "selection_minimum (sublist i (j+1) xs) (Znth j xs 0)" using S6 H by blast
    show ?thesis using P unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_3_2 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n xs i k j
  proof -
    note S = proof_of_optimized_selection_sort_entail_wit_3_2_split_goal_1
    note S1 = spec[OF S, of input]
    note S2 = spec[OF S1, of n]
    note S3 = spec[OF S2, of xs]
    note S4 = spec[OF S3, of i]
    note S5 = spec[OF S4, of k]
    note S6 = spec[OF S5, of j]
    have P: "selection_minimum (sublist i (j+1) xs) (Znth k xs 0)" using S6 H by blast
    show ?thesis using P unfolding DerivedNamesSig.derivable1_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_1 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_4_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    note S1 = proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_1[THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=xs], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=j]]
    note S2 = proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_2[THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=xs], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=j]]
    note S3 = proof_of_optimized_selection_sort_entail_wit_4_1_split_goal_3[THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=xs], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=j]]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using S1 S2 S3 P by auto
  qed
  done

lemma proof_of_optimized_selection_sort_entail_wit_4_2 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_entail_wit_4_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises P for input n xs i k j
  proof -
    note S1 = proof_of_optimized_selection_sort_entail_wit_4_2_split_goal_1[THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=xs], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=j]]
    note S2 = proof_of_optimized_selection_sort_entail_wit_4_2_split_goal_2[THEN spec[where x=input], THEN spec[where x=n], THEN spec[where x=xs], THEN spec[where x=i], THEN spec[where x=k], THEN spec[where x=j]]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using S1 S2 P by auto
  qed
  done

lemma proof_of_optimized_selection_sort_return_wit_1 [optimized_selection_sort_goal_vc_proofs]: "vc.optimized_selection_sort_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for input n cur i
  proof -
    note S0 = proof_of_optimized_selection_sort_return_wit_1_split_goal_1
    note S1 = spec[OF S0, of input]
    note S2 = spec[OF S1, of n]
    note S3 = spec[OF S2, of cur]
    note S4 = spec[OF S3, of i]
    note R1 = mp[OF S4 H(1)]
    note R2 = mp[OF R1 H(2)]
    note R3 = mp[OF R2 H(3)]
    note R4 = mp[OF R3 H(4)]
    note R5 = mp[OF R4 H(5)]
    note R6 = mp[OF R5 H(6)]
    note R7 = mp[OF R6 H(7)]
    note R8 = mp[OF R7 H(8)]
    note R9 = mp[OF R8 H(9)]
    note R10 = mp[OF R9 H(10)]
    note RES = mp[OF R10 H(11)]
    show ?thesis using RES
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

end

end
