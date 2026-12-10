theory sll_proof_manual
  imports sll_goal sll_proof_auto "Strategy_sll.sll_strategy_proof"

  sll_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sll_goal.sll_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_length_safety_wit_2_split_goal_1: "vc.length_safety_wit_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: Zlength_def)

lemma proof_of_length_safety_wit_2_split_goal_2: "vc.length_safety_wit_2_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: Zlength_def)

lemma proof_of_length_entail_wit_1_split_goal_1: "vc.length_entail_wit_1_split_goal_1"
  by (simp add: Zlength_def)

lemma proof_of_length_entail_wit_1_split_goal_2: "vc.length_entail_wit_1_split_goal_2"
  by simp

lemma proof_of_length_return_wit_1_split_goal_1: "vc.length_return_wit_1_split_goal_1"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal premises H for l pp xs ys n p
  proof -
    have z: "QCP32BE_Operations.sll p ys \<subseteq> DerivedNamesSig.coq_prop (ys = [])"
      using QCP32BE_Operations.sll_zero[of p ys] H
      unfolding CNotation.NULL_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
    show ?thesis using z H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done
qed

lemma proof_of_length_return_wit_1_split_goal_spatial: "vc.length_return_wit_1_split_goal_spatial"
  proof -
  show ?thesis
  apply (intro allI impI)
  subgoal for l pp xs ys n p
    using QCP32BE_Operations.sllseg_sll[of pp p xs ys]
    by simp
  done
qed

lemma proof_of_reverse_entail_wit_1_split_goal_1: "vc.reverse_entail_wit_1_split_goal_1"
  by simp

lemma proof_of_reverse_entail_wit_3_split_goal_1: "vc.reverse_entail_wit_3_split_goal_1"
  by (simp add: append_assoc)

lemma proof_of_reverse_return_wit_1_split_goal_1: "vc.reverse_return_wit_1_split_goal_1"
  proof -
    show ?thesis
    unfolding Interface.DerivedNamesSig.derivable1_def
      Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.truep_def
    apply (intro allI impI)
    subgoal for l l1 l2 v
      by (cases l2; auto simp: CNotation.NULL_def
        Interface.DerivedNamesSig.andp_def
        Interface.DerivedNamesSig.coq_prop_def)
    done
  qed

lemma proof_of_reverse_return_wit_1_split_goal_spatial: "vc.reverse_return_wit_1_split_goal_spatial"
  proof -
    show ?thesis
    unfolding Interface.DerivedNamesSig.derivable1_def
      Interface.DerivedNamesSig.coq_prop_def
      Interface.DerivedNamesSig.andp_def
      Interface.DerivedNamesSig.truep_def
    apply (intro allI impI)
    subgoal for l l1 l2 v
      by (cases l2; auto simp: CNotation.NULL_def
        Interface.DerivedNamesSig.andp_def
        Interface.DerivedNamesSig.coq_prop_def)
    done
  qed

lemma proof_of_reverse_alter_style1_entail_wit_1_split_goal_1: "vc.reverse_alter_style1_entail_wit_1_split_goal_1"
  by simp

lemma proof_of_reverse_alter_style1_entail_wit_3_split_goal_1: "vc.reverse_alter_style1_entail_wit_3_split_goal_1"
  by (simp add: append_assoc)

lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_1: "vc.reverse_alter_style1_return_wit_1_split_goal_1"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_1
    .
  qed

lemma proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial: "vc.reverse_alter_style1_return_wit_1_split_goal_spatial"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_spatial
    .
  qed

lemma proof_of_reverse_alter_style2_entail_wit_1_split_goal_1: "vc.reverse_alter_style2_entail_wit_1_split_goal_1"
  by simp

lemma proof_of_reverse_alter_style2_entail_wit_3_split_goal_1: "vc.reverse_alter_style2_entail_wit_3_split_goal_1"
  by (simp add: append_assoc)

lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_1: "vc.reverse_alter_style2_return_wit_1_split_goal_1"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_1
    .
  qed

lemma proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial: "vc.reverse_alter_style2_return_wit_1_split_goal_spatial"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_spatial
    .
  qed

lemma proof_of_reverse_alter_style3_entail_wit_2_split_goal_1: "vc.reverse_alter_style3_entail_wit_2_split_goal_1"
  by simp

lemma proof_of_reverse_alter_style3_entail_wit_4_split_goal_1: "vc.reverse_alter_style3_entail_wit_4_split_goal_1"
  by (simp add: append_assoc)

lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_1: "vc.reverse_alter_style3_return_wit_1_split_goal_1"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_1
    .
  qed

lemma proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial: "vc.reverse_alter_style3_return_wit_1_split_goal_spatial"
  proof -
    show ?thesis
    using proof_of_reverse_return_wit_1_split_goal_spatial
    .
  qed

lemma proof_of_append_entail_wit_2_split_goal_1: "vc.append_entail_wit_2_split_goal_1"
  by simp

lemma proof_of_append_return_wit_2_split_goal_1: "vc.append_return_wit_2_split_goal_1"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.coq_prop_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_return_wit_2_split_goal_spatial: "vc.append_return_wit_2_split_goal_spatial"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_long_entail_wit_2_split_goal_1: "vc.append_long_entail_wit_2_split_goal_1"
  by simp

lemma proof_of_append_long_return_wit_2_split_goal_1: "vc.append_long_return_wit_2_split_goal_1"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.coq_prop_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_long_return_wit_2_split_goal_spatial: "vc.append_long_return_wit_2_split_goal_spatial"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_long_return_wit_3_split_goal_1: "vc.append_long_return_wit_3_split_goal_1"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.coq_prop_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_long_return_wit_3_split_goal_spatial: "vc.append_long_return_wit_3_split_goal_spatial"
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.truep_def
  by (auto dest: zero_resource__append_lists)

lemma proof_of_append_2p_return_wit_1_split_goal_spatial: "vc.append_2p_return_wit_1_split_goal_spatial"
  by (intro allI; rule sll_lib.QCP32BE_Operations.sllseg_sll)

lemma proof_of_length_safety_wit_2 [sll_goal_vc_proofs]: "vc.length_safety_wit_2"
  proof -
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l pp xs ys zs q a n p
    proof -
      note A = proof_of_length_safety_wit_2_split_goal_1
        [THEN spec, of l, THEN spec, of pp, THEN spec, of xs,
          THEN spec, of ys, THEN spec, of zs, THEN spec, of q,
          THEN spec, of a, THEN spec, of n, THEN spec, of p]
      note B = proof_of_length_safety_wit_2_split_goal_2
        [THEN spec, of l, THEN spec, of pp, THEN spec, of xs,
          THEN spec, of ys, THEN spec, of zs, THEN spec, of q,
          THEN spec, of a, THEN spec, of n, THEN spec, of p]
      show ?thesis using A B H
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
    qed
    done
qed

lemma proof_of_length_entail_wit_1 [sll_goal_vc_proofs]: "vc.length_entail_wit_1"
  apply (rule disjI2)
  using proof_of_length_entail_wit_1_split_goal_1 proof_of_length_entail_wit_1_split_goal_2
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto

lemma proof_of_length_entail_wit_3 [sll_goal_vc_proofs]: "vc.length_entail_wit_3"
  proof -
  show ?thesis
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for l pp xs ys zs q a n p
  proof -
    let ?D = "store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''data''))) a"
    let ?P = "store_ptr (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const p (FET_alias ''list'')) ''next''))) q"
    let ?S = "QCP32BE_Operations.sllseg"
    let ?L = "QCP32BE_Operations.sll"
    let ?sep = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    have nz: "p \<noteq> CNotation.NULL" using H by (simp add: CNotation.NULL_def)
    have one: "?sep ?D ?P \<subseteq> ?S p q [a]"
      using QCP32BE_Operations.sllseg_len1[OF nz, of a q]
      unfolding DerivedNamesSig.derivable1_def by blast
    have app: "?sep (?S pp p xs) (?S p q [a]) \<subseteq> ?S pp q (xs@[a])"
      using QCP32BE_Operations.sllseg_sllseg[of pp p xs q "[a]"]
      unfolding DerivedNamesSig.derivable1_def by blast
    have seg: "?sep (?sep ?D ?P) (?S pp p xs) \<subseteq> ?S pp q (xs@[a])"
      using one app unfolding DerivedNamesSig.sepcon_def
      by (blast intro: FunAssertion.SL.join_comm)
    have frame: "?sep (?sep (?sep ?D ?P) (?S pp p xs)) (?L q zs)
       \<subseteq> ?sep (?S pp q (xs@[a])) (?L q zs)"
      using seg unfolding DerivedNamesSig.sepcon_def by blast
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (rule exI[where x="xs@[a]"])
      apply (rule exI[where x=zs])
      using H frame by (auto simp: Zlength_def)
  qed
  done
qed

lemma proof_of_length_return_wit_1 [sll_goal_vc_proofs]: "vc.length_return_wit_1"
  proof -
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l pp xs ys n p
    proof -
      note A = proof_of_length_return_wit_1_split_goal_1
        [THEN spec, of l, THEN spec, of pp, THEN spec, of xs, THEN spec, of ys, THEN spec, of n, THEN spec, of p]
      note B = proof_of_length_return_wit_1_split_goal_spatial
        [THEN spec, of l, THEN spec, of pp, THEN spec, of xs, THEN spec, of ys, THEN spec, of n, THEN spec, of p]
      show ?thesis using A B H
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
    qed
    done
qed

lemma proof_of_reverse_entail_wit_1 [sll_goal_vc_proofs]: "vc.reverse_entail_wit_1"
  apply (rule disjI2)
  using proof_of_reverse_entail_wit_1_split_goal_1
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.truep_def
  by simp

lemma proof_of_reverse_entail_wit_3 [sll_goal_vc_proofs]: "vc.reverse_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l l1 l2 tail a v
  proof -
    have E: "l = rev (a # l1) @ tail"
      by (rule proof_of_reverse_entail_wit_3_split_goal_1
          [rule_format, OF H])
    show ?thesis using E
      unfolding Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
        Interface.DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_reverse_return_wit_1 [sll_goal_vc_proofs]: "vc.reverse_return_wit_1"
  proof -
    show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l l1 l2 v
    proof -
      note L = H(1) and V = H(2)
      note P0 = proof_of_reverse_return_wit_1_split_goal_1
      note P1 = P0[THEN spec, of l]
      note P2 = P1[THEN spec, of l1]
      note P3 = P2[THEN spec, of l2]
      note P4 = P3[THEN spec, of v]
      note S0 = proof_of_reverse_return_wit_1_split_goal_spatial
      note S1 = S0[THEN spec, of l]
      note S2 = S1[THEN spec, of l1]
      note S3 = S2[THEN spec, of l2]
      note S4 = S3[THEN spec, of v]
      show ?thesis
        using P4[THEN mp, OF L, THEN mp, OF V]
          S4[THEN mp, OF L, THEN mp, OF V]
        unfolding Interface.DerivedNamesSig.derivable1_def
          Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.truep_def by blast
    qed
    done
  qed

lemma proof_of_reverse_alter_style1_entail_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style1_entail_wit_1"
  apply (rule disjI2)
  using proof_of_reverse_alter_style1_entail_wit_1_split_goal_1
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.truep_def
  by simp

lemma proof_of_reverse_alter_style1_entail_wit_3 [sll_goal_vc_proofs]: "vc.reverse_alter_style1_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l l1 l2 a tail v
  proof -
    have E: "l = rev (a # l1) @ tail"
      by (rule proof_of_reverse_alter_style1_entail_wit_3_split_goal_1
          [rule_format, OF H])
    show ?thesis using E
      unfolding Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
        Interface.DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_reverse_alter_style1_return_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style1_return_wit_1"
  proof -
    show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l l1 l2 v
    proof -
      note L = H(1) and V = H(2)
      note P0 = proof_of_reverse_alter_style1_return_wit_1_split_goal_1
      note P1 = P0[THEN spec, of l]
      note P2 = P1[THEN spec, of l1]
      note P3 = P2[THEN spec, of l2]
      note P4 = P3[THEN spec, of v]
      note S0 = proof_of_reverse_alter_style1_return_wit_1_split_goal_spatial
      note S1 = S0[THEN spec, of l]
      note S2 = S1[THEN spec, of l1]
      note S3 = S2[THEN spec, of l2]
      note S4 = S3[THEN spec, of v]
      show ?thesis
        using P4[THEN mp, OF L, THEN mp, OF V]
          S4[THEN mp, OF L, THEN mp, OF V]
        unfolding Interface.DerivedNamesSig.derivable1_def
          Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.truep_def by blast
    qed
    done
  qed

lemma proof_of_reverse_alter_style2_entail_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style2_entail_wit_1"
  apply (rule disjI2)
  using proof_of_reverse_alter_style2_entail_wit_1_split_goal_1
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.truep_def
  by simp

lemma proof_of_reverse_alter_style2_entail_wit_3 [sll_goal_vc_proofs]: "vc.reverse_alter_style2_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l l1 l2 v a tail
  proof -
    have E: "l = rev (a # l1) @ tail"
      by (rule proof_of_reverse_alter_style2_entail_wit_3_split_goal_1
          [rule_format, OF H])
    show ?thesis using E
      unfolding Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
        Interface.DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_reverse_alter_style2_return_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style2_return_wit_1"
  proof -
    show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l l1 l2 v
    proof -
      note L = H(1) and V = H(2)
      note P0 = proof_of_reverse_alter_style2_return_wit_1_split_goal_1
      note P1 = P0[THEN spec, of l]
      note P2 = P1[THEN spec, of l1]
      note P3 = P2[THEN spec, of l2]
      note P4 = P3[THEN spec, of v]
      note S0 = proof_of_reverse_alter_style2_return_wit_1_split_goal_spatial
      note S1 = S0[THEN spec, of l]
      note S2 = S1[THEN spec, of l1]
      note S3 = S2[THEN spec, of l2]
      note S4 = S3[THEN spec, of v]
      show ?thesis
        using P4[THEN mp, OF L, THEN mp, OF V]
          S4[THEN mp, OF L, THEN mp, OF V]
        unfolding Interface.DerivedNamesSig.derivable1_def
          Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.truep_def by blast
    qed
    done
  qed

lemma proof_of_reverse_alter_style3_entail_wit_2 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_entail_wit_2"
  apply (rule disjI2)
  using proof_of_reverse_alter_style3_entail_wit_2_split_goal_1
  unfolding Interface.DerivedNamesSig.derivable1_def
    Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
    Interface.DerivedNamesSig.truep_def
  by simp

lemma proof_of_reverse_alter_style3_entail_wit_4 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l l1 l2 tail a v
  proof -
    have E: "l = rev (a # l1) @ tail"
      by (rule proof_of_reverse_alter_style3_entail_wit_4_split_goal_1
          [rule_format, OF H])
    show ?thesis using E
      unfolding Interface.DerivedNamesSig.derivable1_def
        Interface.DerivedNamesSig.andp_def Interface.DerivedNamesSig.coq_prop_def
        Interface.DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_reverse_alter_style3_return_wit_1 [sll_goal_vc_proofs]: "vc.reverse_alter_style3_return_wit_1"
  proof -
    show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises H for l l1 l2 v
    proof -
      note L = H(1) and V = H(2)
      note P0 = proof_of_reverse_alter_style3_return_wit_1_split_goal_1
      note P1 = P0[THEN spec, of l]
      note P2 = P1[THEN spec, of l1]
      note P3 = P2[THEN spec, of l2]
      note P4 = P3[THEN spec, of v]
      note S0 = proof_of_reverse_alter_style3_return_wit_1_split_goal_spatial
      note S1 = S0[THEN spec, of l]
      note S2 = S1[THEN spec, of l1]
      note S3 = S2[THEN spec, of l2]
      note S4 = S3[THEN spec, of v]
      show ?thesis
        using P4[THEN mp, OF L, THEN mp, OF V]
          S4[THEN mp, OF L, THEN mp, OF V]
        unfolding Interface.DerivedNamesSig.derivable1_def
          Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.truep_def by blast
    qed
    done
  qed

lemma proof_of_append_entail_wit_2 [sll_goal_vc_proofs]: "vc.append_entail_wit_2"
  apply (rule disjI2)
  using proof_of_append_entail_wit_2_split_goal_1
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.coq_prop_def
  by auto

lemma proof_of_append_entail_wit_4 [sll_goal_vc_proofs]: "vc.append_entail_wit_4"
  unfolding  Interface.DerivedNamesSig.derivable1_def
    apply (rule disjI1)
    apply (intro allI impI)
    subgoal premises H for xs ys xp yp prefix bs cs d n t a v u m
    proof -
      have NZ: "t \<noteq> CNotation.NULL" using H by (auto simp: CNotation.NULL_def)
      note S = sll_lib.QCP32BE_Operations.sllseg_len1[OF NZ,
        where a=a and y=u,
        unfolded Interface.DerivedNamesSig.derivable1_def, folded subset_iff]
      have C: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (sll_lib.QCP32BE_Operations.sllseg xp t prefix)
          (sll_lib.QCP32BE_Operations.sllseg t u [a])
        \<subseteq> sll_lib.QCP32BE_Operations.sllseg xp u (prefix @ [a])"
        by (rule sll_lib.QCP32BE_Operations.sllseg_sllseg[
          unfolded Interface.DerivedNamesSig.derivable1_def, folded subset_iff])
      note F = append_frame__append_lists[OF S C]
      show ?thesis
        unfolding Interface.DerivedNamesSig.exp_def Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.coq_prop_def
        apply (simp only: mem_Collect_eq)
        apply (rule exI[where x="prefix @ [a]"], rule exI[where x=cs], rule exI[where x=d], rule exI[where x=n])
        using F H
        by (auto simp only: mem_Collect_eq HOL.simp_thms subset_iff append_assoc append_Nil append_Cons)
    qed
    done

lemma proof_of_append_return_wit_1 [sll_goal_vc_proofs]: "vc.append_return_wit_1"
  proof (rule disjI1, intro allI impI)
  fix l2 l1 :: "int list" and x_pre y_pre u t_next :: int
    and l1a :: "int list" and t_data t :: int and l1b :: "int list"
  assume U: "u=0" and E: "l1a @ (t_data # l1b) = l1"
    and X: "x_pre\<noteq>0" and T: "t\<noteq>0" and N: "t_next=u"

  let ?D = "store_int (CNotation.eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const t (FET_alias ''list'')) ''data''))) t_data"
  let ?P = "store_ptr (CNotation.eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const t (FET_alias ''list'')) ''next''))) y_pre"
  let ?S = "(QCP32BE_Operations.sllseg) x_pre t l1a"
  let ?Z = "(QCP32BE_Operations.sll) u l1b"
  let ?Y = "(QCP32BE_Operations.sll) y_pre l2"
  show "DerivedNamesSig.derivable1
      ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Z) ?Y)
      ((QCP32BE_Operations.sll) x_pre (l1 @ l2))"
  proof (unfold DerivedNamesSig.derivable1_def, intro allI impI)
    fix m
    assume M: "m \<in> (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Z) ?Y"
    have zero: "?Z = (if l1b=[] then (DerivedNamesSig.emp FunAssertion.SL.is_unit) else {})"
      using U by (cases l1b; simp add: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    have empty: "l1b=[]"
      using M unfolding zero by (cases "l1b=[]"; simp only: if_True if_False QCP32BE_Operations.sep_empty; blast)
    have unit: "?Z = (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    proof -
      have branch: "(if l1b=[] then (DerivedNamesSig.emp FunAssertion.SL.is_unit) else {}) =
          (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
        using empty by simp
      show ?thesis by (rule trans[OF zero branch])
    qed
    have resource: "m \<in> (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y"
      using M unfolding unit by (simp only: QCP32BE_Operations.sep_unit)
    have permutation: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y =
        (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)"
    proof -
      have "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y =
          (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P)) ?Y"
        by (subst QCP32BE_Operations.sep_comm[of "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P" ?S], rule refl)
      also have "... = (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)"
        by (rule QCP32BE_Operations.sep_assoc)
      finally show ?thesis .
    qed
    have node: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y \<subseteq> (QCP32BE_Operations.sll) t (t_data # l2)"
      using T unfolding QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
        CNotation.NULL_def by auto
    have framed: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)
        \<subseteq> (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((QCP32BE_Operations.sll) t (t_data # l2))"
      by (rule QCP32BE_Operations.sep_subset[OF node])
    have joined: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((QCP32BE_Operations.sll) t (t_data # l2))
        \<subseteq> (QCP32BE_Operations.sll) x_pre (l1a @ (t_data # l2))"
      using QCP32BE_Operations.sllseg_sll[of x_pre t l1a "t_data # l2"]
      unfolding DerivedNamesSig.derivable1_def by blast
    have result: "m \<in> (QCP32BE_Operations.sll) x_pre (l1a @ (t_data # l2))"
      using resource permutation framed joined by blast
    have base: "l1 = l1a @ [t_data]"
      by (rule sym, rule E[unfolded empty])
    have lists: "l1 @ l2 = l1a @ (t_data # l2)"
      by (simp only: base append_assoc append_Cons append_Nil)
    show "m \<in> (QCP32BE_Operations.sll) x_pre (l1 @ l2)"
      using result by (simp only: lists)
  qed
qed

lemma proof_of_append_return_wit_2 [sll_goal_vc_proofs]: "vc.append_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for l1 l2 x_pre
    using proof_of_append_return_wit_2_split_goal_1[
        THEN spec, of l1, THEN spec, of l2, THEN spec, of x_pre]
      proof_of_append_return_wit_2_split_goal_spatial[
        THEN spec, of l1, THEN spec, of x_pre]
    unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    by blast
  done

lemma proof_of_append_long_entail_wit_2 [sll_goal_vc_proofs]: "vc.append_long_entail_wit_2"
  apply (rule disjI2)
  using proof_of_append_long_entail_wit_2_split_goal_1
  unfolding 
    Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    Interface.DerivedNamesSig.coq_prop_def
  by auto

lemma proof_of_append_long_entail_wit_4 [sll_goal_vc_proofs]: "vc.append_long_entail_wit_4"
  unfolding  Interface.DerivedNamesSig.derivable1_def
    apply (rule disjI1)
    apply (intro allI impI)
    subgoal premises H for xs ys xp yp prefix a bs cs d n t v u m
    proof -
      have NZ: "t \<noteq> CNotation.NULL" using H by (auto simp: CNotation.NULL_def)
      note S = sll_lib.QCP32BE_Operations.sllseg_len1[OF NZ,
        where a=a and y=u,
        unfolded Interface.DerivedNamesSig.derivable1_def, folded subset_iff]
      have C: "Interface.DerivedNamesSig.sepcon FunAssertion.SL.join
          (sll_lib.QCP32BE_Operations.sllseg xp t prefix)
          (sll_lib.QCP32BE_Operations.sllseg t u [a])
        \<subseteq> sll_lib.QCP32BE_Operations.sllseg xp u (prefix @ [a])"
        by (rule sll_lib.QCP32BE_Operations.sllseg_sllseg[
          unfolded Interface.DerivedNamesSig.derivable1_def, folded subset_iff])
      note F = append_long_frame__append_lists[OF S C]
      show ?thesis
        unfolding Interface.DerivedNamesSig.exp_def Interface.DerivedNamesSig.andp_def
          Interface.DerivedNamesSig.coq_prop_def
        apply (simp only: mem_Collect_eq)
        apply (rule exI[where x="prefix @ [a]"], rule exI[where x=d], rule exI[where x=cs], rule exI[where x=n])
        using F H
        by (auto simp only: mem_Collect_eq HOL.simp_thms subset_iff append_assoc append_Nil append_Cons)
    qed
    done

lemma proof_of_append_long_return_wit_1 [sll_goal_vc_proofs]: "vc.append_long_return_wit_1"
  proof (rule disjI1, intro allI impI)
  fix l2 l1 :: "int list" and x_pre y_pre u t_next t :: int
    and l1a :: "int list" and b :: int and l1c :: "int list"
  assume U: "u=0" and E: "l1a @ (b # l1c) = l1"
    and N: "t_next=u" and T: "t\<noteq>0" and X: "x_pre\<noteq>0"

  let ?D = "store_int (CNotation.eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const t (FET_alias ''list'')) ''data''))) b"
  let ?P = "store_ptr (CNotation.eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const t (FET_alias ''list'')) ''next''))) y_pre"
  let ?S = "(QCP32BE_Operations.sllseg) x_pre t l1a"
  let ?Z = "(QCP32BE_Operations.sll) u l1c"
  let ?Y = "(QCP32BE_Operations.sll) y_pre l2"
  show "DerivedNamesSig.derivable1
      ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Z) ?Y)
      ((QCP32BE_Operations.sll) x_pre (l1 @ l2))"
  proof (unfold DerivedNamesSig.derivable1_def, intro allI impI)
    fix m
    assume M: "m \<in> (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Z) ?Y"
    have zero: "?Z = (if l1c=[] then (DerivedNamesSig.emp FunAssertion.SL.is_unit) else {})"
      using U by (cases l1c; simp add: CNotation.NULL_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
    have empty: "l1c=[]"
      using M unfolding zero by (cases "l1c=[]"; simp only: if_True if_False QCP32BE_Operations.sep_empty; blast)
    have unit: "?Z = (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
    proof -
      have branch: "(if l1c=[] then (DerivedNamesSig.emp FunAssertion.SL.is_unit) else {}) =
          (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
        using empty by simp
      show ?thesis by (rule trans[OF zero branch])
    qed
    have resource: "m \<in> (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y"
      using M unfolding unit by (simp only: QCP32BE_Operations.sep_unit)
    have permutation: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y =
        (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)"
    proof -
      have "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?S) ?Y =
          (DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P)) ?Y"
        by (subst QCP32BE_Operations.sep_comm[of "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P" ?S], rule refl)
      also have "... = (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)"
        by (rule QCP32BE_Operations.sep_assoc)
      finally show ?thesis .
    qed
    have node: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y \<subseteq> (QCP32BE_Operations.sll) t (b # l2)"
      using T unfolding QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
        CNotation.NULL_def by auto
    have framed: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((DerivedNamesSig.sepcon FunAssertion.SL.join) ((DerivedNamesSig.sepcon FunAssertion.SL.join) ?D ?P) ?Y)
        \<subseteq> (DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((QCP32BE_Operations.sll) t (b # l2))"
      by (rule QCP32BE_Operations.sep_subset[OF node])
    have joined: "(DerivedNamesSig.sepcon FunAssertion.SL.join) ?S ((QCP32BE_Operations.sll) t (b # l2))
        \<subseteq> (QCP32BE_Operations.sll) x_pre (l1a @ (b # l2))"
      using QCP32BE_Operations.sllseg_sll[of x_pre t l1a "b # l2"]
      unfolding DerivedNamesSig.derivable1_def by blast
    have result: "m \<in> (QCP32BE_Operations.sll) x_pre (l1a @ (b # l2))"
      using resource permutation framed joined by blast
    have base: "l1 = l1a @ [b]"
      by (rule sym, rule E[unfolded empty])
    have lists: "l1 @ l2 = l1a @ (b # l2)"
      by (simp only: base append_assoc append_Cons append_Nil)
    show "m \<in> (QCP32BE_Operations.sll) x_pre (l1 @ l2)"
      using result by (simp only: lists)
  qed
qed

lemma proof_of_append_long_return_wit_2 [sll_goal_vc_proofs]: "vc.append_long_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for l1 l2 x_pre a l1b xn
    using proof_of_append_long_return_wit_2_split_goal_1[
        THEN spec, of l1, THEN spec, of l2, THEN spec, of x_pre,
        THEN spec, of a, THEN spec, of l1b, THEN spec, of xn]
      proof_of_append_long_return_wit_2_split_goal_spatial[
        THEN spec, of l1, THEN spec, of x_pre, THEN spec, of a,
        THEN spec, of l1b, THEN spec, of xn]
    unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    by blast
  done

lemma proof_of_append_long_return_wit_3 [sll_goal_vc_proofs]: "vc.append_long_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal for l1 l2 x_pre
    using proof_of_append_long_return_wit_3_split_goal_1[
        THEN spec, of l1, THEN spec, of l2, THEN spec, of x_pre]
      proof_of_append_long_return_wit_3_split_goal_spatial[
        THEN spec, of l1, THEN spec, of x_pre]
    unfolding Interface.DerivedNamesSig.derivable1_def Interface.DerivedNamesSig.andp_def
    by blast
  done

lemma proof_of_append_2p_entail_wit_1 [sll_goal_vc_proofs]: "vc.append_2p_entail_wit_1"
  proof -
  show ?thesis
    apply (rule disjI1)
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for l1 l2 x y m
    proof -
      have N: "sll_lib.QCP32BE_Operations.sllbseg (eval_addr_expr (RE_addr_of (LE_var ''x'')))
          (eval_addr_expr (RE_addr_of (LE_var ''x''))) [] = (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
        by (auto simp only: sll_lib.QCP32BE_Operations.sllbseg.simps DerivedNamesSig.andp_def
            DerivedNamesSig.coq_prop_def)
      show ?thesis
        apply (simp only: DerivedNamesSig.exp_def mem_Collect_eq)
        apply (rule exI[where x="[]"], rule exI[where x=l1])
        using H
        by (simp only: append_Nil N sll_lib.QCP32BE_Operations.sep_unit DerivedNamesSig.andp_def
            DerivedNamesSig.coq_prop_def mem_Collect_eq HOL.simp_thms)
    qed
    done
qed

lemma proof_of_append_2p_entail_wit_2 [sll_goal_vc_proofs]: "vc.append_2p_entail_wit_2"
  proof -
  let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
  have LC: "?S A (?S B C) = ?S B (?S A C)" for A B C
    by (metis sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm)
  have MONO: "A \<subseteq> B \<Longrightarrow> C \<subseteq> D \<Longrightarrow> ?S A C \<subseteq> ?S B D" for A B C D
    unfolding DerivedNamesSig.sepcon_def by blast
  show ?thesis
    apply (rule disjI1)
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for l1 l2 y a b p v m
    proof (cases b)
      case Nil
      have E: "sll_lib.QCP32BE_Operations.sll v b = {}"
        using H(2) Nil
        by (auto simp only: sll_lib.QCP32BE_Operations.sll.simps DerivedNamesSig.andp_def
            DerivedNamesSig.coq_prop_def CNotation.NULL_def)
      show ?thesis using H(3) E by (simp only: sll_lib.QCP32BE_Operations.sep_empty empty_iff HOL.simp_thms)
    next
      case (Cons h t)
      let ?X = "eval_addr_expr (RE_addr_of (LE_var ''x''))"
      let ?N = "eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const v (FET_alias ''list'')) ''next''))"
      let ?D = "store_int (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const v (FET_alias ''list'')) ''data''))) h"
      obtain z where M0: "m \<in> ?S (?S (?S (store_ptr p v) (sll_lib.QCP32BE_Operations.sllbseg ?X p a))
          (?S (?S ?D (store_ptr ?N z)) (sll_lib.QCP32BE_Operations.sll z t))) (sll_lib.QCP32BE_Operations.sll y l2)"
        using H(2,3)
        apply (simp only: Cons sll_lib.QCP32BE_Operations.sll.simps sll_lib.QCP32BE_Operations.sep_pure_right sll_lib.QCP32BE_Operations.sep_pure_left
            sll_lib.QCP32BE_Operations.sep_exp_right sll_lib.QCP32BE_Operations.sep_exp_left)
        by (auto simp only: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.exp_def CNotation.NULL_def mem_Collect_eq HOL.simp_thms)
      have ONE: "?S (store_ptr p v) ?D \<subseteq> sll_lib.QCP32BE_Operations.sllbseg p ?N [h]"
        using sll_lib.QCP32BE_Operations.sllbseg_len1[OF H(2)]
        unfolding DerivedNamesSig.derivable1_def by blast
      have APP: "?S (sll_lib.QCP32BE_Operations.sllbseg ?X p a) (?S (store_ptr p v) ?D)
          \<subseteq> sll_lib.QCP32BE_Operations.sllbseg ?X ?N (a @ [h])"
      proof (rule subset_trans)
        show "?S (sll_lib.QCP32BE_Operations.sllbseg ?X p a) (?S (store_ptr p v) ?D)
            \<subseteq> ?S (sll_lib.QCP32BE_Operations.sllbseg ?X p a) (sll_lib.QCP32BE_Operations.sllbseg p ?N [h])"
          by (rule sll_lib.QCP32BE_Operations.sep_subset[OF ONE])
        show "?S (sll_lib.QCP32BE_Operations.sllbseg ?X p a) (sll_lib.QCP32BE_Operations.sllbseg p ?N [h])
            \<subseteq> sll_lib.QCP32BE_Operations.sllbseg ?X ?N (a @ [h])"
          using sll_lib.QCP32BE_Operations.sllbseg_sllbseg unfolding DerivedNamesSig.derivable1_def by blast
      qed
      have M1: "m \<in> ?S (?S (sll_lib.QCP32BE_Operations.sllbseg ?X p a) (?S (store_ptr p v) ?D))
          (?S (store_ptr ?N z) (?S (sll_lib.QCP32BE_Operations.sll z t) (sll_lib.QCP32BE_Operations.sll y l2)))"
        using M0 by (simp only: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm LC)
      have M2: "m \<in> ?S (sll_lib.QCP32BE_Operations.sllbseg ?X ?N (a @ [h]))
          (?S (store_ptr ?N z) (?S (sll_lib.QCP32BE_Operations.sll z t) (sll_lib.QCP32BE_Operations.sll y l2)))"
        by (rule subsetD[OF MONO[OF APP subset_refl] M1])
      have M3: "m \<in> ?S (?S (?S (store_ptr ?N z) (sll_lib.QCP32BE_Operations.sllbseg ?X ?N (a @ [h]))) (sll_lib.QCP32BE_Operations.sll z t)) (sll_lib.QCP32BE_Operations.sll y l2)"
        using M2 by (simp only: sll_lib.QCP32BE_Operations.sep_assoc sll_lib.QCP32BE_Operations.sep_comm LC)
      have EQ: "(a @ [h]) @ t = l1" using H(1) Cons by simp
      show ?thesis
        apply (simp only: DerivedNamesSig.exp_def mem_Collect_eq)
        apply (rule exI[where x="a @ [h]"], rule exI[where x=t], rule exI[where x=z])
        using M3 EQ
        by (simp only: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            mem_Collect_eq HOL.simp_thms)
    qed
    done
qed

lemma proof_of_append_2p_entail_wit_3 [sll_goal_vc_proofs]: "vc.append_2p_entail_wit_3"
  proof -
  let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
  have MONO: "A \<subseteq> B \<Longrightarrow> C \<subseteq> D \<Longrightarrow> ?S A C \<subseteq> ?S B D" for A B C D
    unfolding DerivedNamesSig.sepcon_def by blast
  show ?thesis
    apply (rule disjI1)
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for l1 l2 y a b p v m
    proof -
      let ?X = "eval_addr_expr (RE_addr_of (LE_var ''x''))"
      have Z: "sll_lib.QCP32BE_Operations.sll v b = (if b=[] then (DerivedNamesSig.emp FunAssertion.SL.is_unit) else {})"
        using H(2) by (cases b; auto simp: sll_lib.QCP32BE_Operations.sll.simps
            DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def CNotation.NULL_def)
      have B: "b=[]" and M: "m \<in> ?S (?S (store_ptr p y) (sll_lib.QCP32BE_Operations.sllbseg ?X p a)) (sll_lib.QCP32BE_Operations.sll y l2)"
        using H(3) unfolding Z
        by (cases "b=[]"; simp only: if_True if_False sll_lib.QCP32BE_Operations.sep_empty sll_lib.QCP32BE_Operations.sep_unit
            empty_iff HOL.simp_thms; blast)+
      have A: "a=l1" using H(1) B by simp
      have STEP: "?S (store_ptr p y) (sll_lib.QCP32BE_Operations.sllbseg ?X p a) \<subseteq>
          DerivedNamesSig.exp (\<lambda>t. ?S (store_ptr ?X t) (sll_lib.QCP32BE_Operations.sllseg t y l1))"
        using sll_lib.QCP32BE_Operations.sllbseg_2_sllseg[of ?X p a y]
        unfolding A DerivedNamesSig.derivable1_def
        by (simp only: sll_lib.QCP32BE_Operations.sep_comm subset_iff)
      have M1: "m \<in> ?S (DerivedNamesSig.exp (\<lambda>t. ?S (store_ptr ?X t) (sll_lib.QCP32BE_Operations.sllseg t y l1))) (sll_lib.QCP32BE_Operations.sll y l2)"
        by (rule subsetD[OF MONO[OF STEP subset_refl] M])
      show ?thesis using M1
        unfolding DerivedNamesSig.sepcon_def DerivedNamesSig.exp_def by blast
    qed
    done
qed

lemma proof_of_append_2p_return_wit_1 [sll_goal_vc_proofs]: "vc.append_2p_return_wit_1"
  by (rule disjI2; rule proof_of_append_2p_return_wit_1_split_goal_spatial)

end

end
