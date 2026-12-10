theory P040_81A_plug_in_proof_manual
  imports P040_81A_plug_in_goal P040_81A_plug_in_proof_auto

  P040_81A_plug_in_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P040_81A_plug_in_goal.P040_81A_plug_in_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  apply (intro allI impI)
  unfolding Spec_def ReducedFrom_def
  apply (rule exI[where x="[[]]"])
  by (simp add: Positional.sublist_def Znth_def DeletePair_def)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by simp

lemma legacy_solver_entail_wit_1_split_goal_3__retired:
  "(\<forall> (text::(int list)) (n_pre::int).
      ((1 <= n_pre) \<longrightarrow>
      (n_pre <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n_pre = (Zlength text)) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122))))))"
  by blast

lemma proof_of_solver_entail_wit_2_2_split_goal_1: "vc.solver_entail_wit_2_2_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises H for txt0 n0 stk0 idx0 top0
  proof -
    have zero: "top0 = 0" using H(1,9) by linarith
    have empty: "stk0 = []" using H(11) zero by simp
    have bound: "idx0 < Zlength txt0" using H(2,3) by simp
    have prefix: "sublist 0 (idx0+1) txt0 = sublist 0 idx0 txt0 @ [Znth idx0 txt0 0]"
      by (rule prefix_snoc__stack_transitions[OF H(7) bound])
    show ?thesis unfolding prefix
      by (rule Spec_extend_keep_distinct__stack_transitions[OF H(12)]; simp add: empty)
  qed
  done

qed

lemma proof_of_solver_entail_wit_2_2_split_goal_2: "vc.solver_entail_wit_2_2_split_goal_2"
  by simp

lemma proof_of_solver_entail_wit_2_3_split_goal_1: "vc.solver_entail_wit_2_3_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises H for txt0 n0 stk0 idx0 top0
  proof -
    have bound: "idx0 < Zlength txt0" using H(3,4) by simp
    have prefix: "sublist 0 (idx0+1) txt0 = sublist 0 idx0 txt0 @ [Znth idx0 txt0 0]"
      by (rule prefix_snoc__stack_transitions[OF H(8) bound])
    have boundary: "stk0 = [] \<or> Znth (Zlength stk0-1) stk0 0 \<noteq> Znth idx0 txt0 0"
      using H(1,12) by simp
    show ?thesis unfolding prefix
      by (rule Spec_extend_keep_distinct__stack_transitions[OF H(13) boundary])
  qed
  done

qed

lemma proof_of_solver_entail_wit_2_3_split_goal_2: "vc.solver_entail_wit_2_3_split_goal_2"
  by simp

lemma proof_of_solver_entail_wit_1 [P040_81A_plug_in_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note S1 = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    note S2 = proof_of_solver_entail_wit_1_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S1 S2
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P040_81A_plug_in_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for txt0 n0 out0 stk0 idx0 top0
  proof -
    let ?st = "sublist 0 (top0-1) stk0"
    let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    have bounds: "0 \<le> top0-1" "top0-1 \<le> top0" "top0 \<le> n0+1"
      using H(2,3,11) by linarith+
    have ne: "stk0 \<noteq> []" using H(2,12) by auto
    have boundary: "Znth (Zlength stk0-1) stk0 0 = Znth idx0 txt0 0"
      using H(1,12) by simp
    have bound: "idx0 < Zlength txt0" using H(3,4) by simp
    have prefix: "sublist 0 (idx0+1) txt0 = sublist 0 idx0 txt0 @ [Znth idx0 txt0 0]"
      by (rule prefix_snoc__stack_transitions[OF H(8) bound])
    have spec: "Spec (sublist 0 (idx0+1) txt0) ?st"
      using Spec_extend_drop_equal__stack_transitions[OF H(13) ne boundary] H(12)
      by (simp only: prefix)
    have len: "top0-1 = Zlength ?st"
      using H(12) bounds by (simp add: sublist_def)
    note split = CharArray.full_split_to_seg[OF bounds(1,2), where x=out0 and xs=stk0]
    note left = CharArray.seg_to_full[where x=out0 and lo=0 and hi="top0-1" and xs="?st"]
    note forget = CharArray.seg_to_undef_seg[where x=out0 and lo="top0-1" and hi=top0 and xs="sublist (top0-1) top0 stk0"]
    note merge = CharArray.undef_seg_merge_to_undef_seg[OF bounds(2,3), where x=out0]
    have transform: "?S (CharArray.full out0 top0 stk0) (CharArray.undef_seg out0 top0 (n0+1)) \<subseteq>
      ?S (CharArray.full out0 (top0-1) ?st) (CharArray.undef_seg out0 (top0-1) (n0+1))"
    proof (rule subsetI)
      fix mem0
      assume mem0: "mem0 \<in> ?S (CharArray.full out0 top0 stk0) (CharArray.undef_seg out0 top0 (n0+1))"
      obtain arr0 tail0 where join0: "FunAssertion.SL.join arr0 tail0 mem0"
        and arr0: "arr0 \<in> CharArray.full out0 top0 stk0"
        and tail0: "tail0 \<in> CharArray.undef_seg out0 top0 (n0+1)"
        using mem0 unfolding DerivedNamesSig.sepcon_def by blast
      have parts0: "arr0 \<in> ?S (CharArray.seg out0 0 (top0-1) ?st)
        (CharArray.seg out0 (top0-1) top0 (sublist (top0-1) top0 stk0))"
        using split arr0 unfolding DerivedNamesSig.derivable1_def by blast
      obtain pref0 cell0 where join1: "FunAssertion.SL.join pref0 cell0 arr0"
        and pref0: "pref0 \<in> CharArray.seg out0 0 (top0-1) ?st"
        and cell0: "cell0 \<in> CharArray.seg out0 (top0-1) top0 (sublist (top0-1) top0 stk0)"
        using parts0 unfolding DerivedNamesSig.sepcon_def by blast
      have pref1: "pref0 \<in> CharArray.full out0 (top0-1) ?st"
        using left pref0 unfolding DerivedNamesSig.derivable1_def by simp
      have cell1: "cell0 \<in> CharArray.undef_seg out0 (top0-1) top0"
        using forget cell0 unfolding DerivedNamesSig.derivable1_def by blast
      obtain rest0 where join2: "FunAssertion.SL.join cell0 tail0 rest0"
        and join3: "FunAssertion.SL.join pref0 rest0 mem0"
        using FunAssertion.SL.join_assoc[OF join1 join0] by blast
      have rest1: "rest0 \<in> ?S (CharArray.undef_seg out0 (top0-1) top0)
        (CharArray.undef_seg out0 top0 (n0+1))"
        using join2 cell1 tail0 unfolding DerivedNamesSig.sepcon_def by blast
      have rest2: "rest0 \<in> CharArray.undef_seg out0 (top0-1) (n0+1)"
        using merge rest1 unfolding DerivedNamesSig.derivable1_def by blast
      show "mem0 \<in> ?S (CharArray.full out0 (top0-1) ?st) (CharArray.undef_seg out0 (top0-1) (n0+1))"
        using join3 pref1 rest2 unfolding DerivedNamesSig.sepcon_def by blast
    qed
    have arithmetic: "0 \<le> idx0+1" "idx0+1 \<le> n0" "0 \<le> top0-1" "top0-1 \<le> idx0+1"
      using H(8,3,11,2) by linarith+
    show ?thesis
      using H(4,5,6,7) arithmetic spec len transform[unfolded subset_iff]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto intro!: exI[where x="?st"])
  qed
  done

qed

lemma proof_of_solver_entail_wit_2_2 [P040_81A_plug_in_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for txt0 n0 stk0 idx0 top0
  proof -
    note S = proof_of_solver_entail_wit_2_2_split_goal_1[rule_format (no_asm), OF H]
    note L = proof_of_solver_entail_wit_2_2_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S L
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

qed

lemma proof_of_solver_entail_wit_2_3 [P040_81A_plug_in_goal_vc_proofs]: "vc.solver_entail_wit_2_3"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for txt0 n0 stk0 idx0 top0
  proof -
    note S = proof_of_solver_entail_wit_2_3_split_goal_1[rule_format (no_asm), OF H]
    note L = proof_of_solver_entail_wit_2_3_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S L
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

qed

lemma proof_of_solver_return_wit_1 [P040_81A_plug_in_goal_vc_proofs]: "vc.solver_return_wit_1"
  proof -
  show ?thesis
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs n out stack i top
  proof -
    have eq: "i = n" using h by linarith
    have slice: "Positional.sublist 0 i xs = xs"
      using h eq by (simp add: Positional.sublist_def)
    have spec: "Spec xs stack" using h slice by simp
    have len: "top = Zlength stack" using h by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=stack])
      using spec len
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done
qed

end

end
