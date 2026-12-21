theory P002_1382A_common_subsequence_proof_manual
  imports P002_1382A_common_subsequence_goal P002_1382A_common_subsequence_proof_auto "Strategy_string.string_strategy_proof"

  P002_1382A_common_subsequence_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P002_1382A_common_subsequence_goal.P002_1382A_common_subsequence_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size P002_1382A_common_subsequence_c_program.ProgramCEnv FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto
*)

lemma proof_of_solver_entail_wit_1_split_goal_spatial: "vc.solver_entail_wit_1_split_goal_spatial"
  unfolding selected_size_char
  unfolding DerivedNamesSig.derivable1_def
  by (simp add: mult_1_right)

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs ys n m seen i v
  proof -
    let ?u = "Znth i xs 0"
    let ?seen = "replace_Znth ?u (1::int) seen"
    have ic: "0 \<le> i \<and> i < n" using H(1,10) by simp
    have rng: "1 \<le> ?u \<and> ?u \<le> 1000" by (rule H(8)[THEN spec, THEN mp, OF ic])
    have head: "Znth ?u ?seen 0 = 1"
      by (rule Znth_replace_Znth_Same; use H(12) rng in linarith)
    show ?thesis
    proof (cases "v = ?u")
      case True
      show ?thesis by (rule exI[where x=i]; use H(10) True in simp)
    next
      case False
      have eq: "Znth v ?seen 0 = Znth v seen 0"
        by (rule Znth_replace_Znth_Diff; use H(12,16) False rng in linarith)
      have b: "(0 \<le> v \<and> v < 1001) \<and> Znth v seen 0 = 1"
        using H(16) eq by simp
      obtain k where k: "(0 \<le> k \<and> k < i) \<and> Znth k xs 0 = v"
        using H(15)[THEN spec, THEN mp, OF b] by (blast 6)
      show ?thesis by (rule exI[where x=k]; use k in auto)
    qed
  qed
  done

lemma proof_of_solver_entail_wit_3_split_goal_2: "vc.solver_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs ys n m seen i v
  proof -
    let ?u = "Znth i xs 0"
    let ?seen = "replace_Znth ?u (1::int) seen"
    have ic: "0 \<le> i \<and> i < n" using H(1,10) by simp
    have rng: "1 \<le> ?u \<and> ?u \<le> 1000" by (rule H(8)[THEN spec, THEN mp, OF ic])
    have head: "Znth ?u ?seen 0 = 1"
      by (rule Znth_replace_Znth_Same; use H(12) rng in linarith)
    show ?thesis
    proof (cases "Znth v xs 0 = ?u")
      case True
      then show ?thesis using head by simp
    next
      case False
      have vc: "0 \<le> v \<and> v < n" using H(1,16) by linarith
      have bound: "1 \<le> Znth v xs 0 \<and> Znth v xs 0 \<le> 1000"
        by (rule H(8)[THEN spec, THEN mp, OF vc])
      have eq: "Znth (Znth v xs 0) ?seen 0 = Znth (Znth v xs 0) seen 0"
        by (rule Znth_replace_Znth_Diff; use H(12) False bound rng in linarith)
      have ne: "v \<noteq> i" using False by auto
      have b: "0 \<le> v \<and> v < i" using ne H(16) by linarith
      show ?thesis unfolding eq by (rule H(14)[THEN spec, THEN mp, OF b])
    qed
  qed
  done

lemma proof_of_solver_entail_wit_3_split_goal_3: "vc.solver_entail_wit_3_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for xs ys n m seen i v
  proof -
    let ?u = "Znth i xs 0"
    let ?seen = "replace_Znth ?u (1::int) seen"
    have ic: "0 \<le> i \<and> i < n" using H(1,10) by simp
    have rng: "1 \<le> ?u \<and> ?u \<le> 1000" by (rule H(8)[THEN spec, THEN mp, OF ic])
    have head: "Znth ?u ?seen 0 = 1"
      by (rule Znth_replace_Znth_Same; use H(12) rng in linarith)
    show ?thesis
    proof (cases "v = ?u")
      case True
      then show ?thesis using head by simp
    next
      case False
      have eq: "Znth v ?seen 0 = Znth v seen 0"
        by (rule Znth_replace_Znth_Diff; use H(12,16) False rng in linarith)
      show ?thesis unfolding eq by (rule H(13)[THEN spec, THEN mp, OF H(16)])
    qed
  qed
  done

lemma proof_of_solver_entail_wit_3_split_goal_4: "vc.solver_entail_wit_3_split_goal_4"
  apply (intro allI impI)
  subgoal premises p
    using p(12) by (simp only: Zlength_replace_Znth)
  done

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  by simp

lemma proof_of_solver_entail_wit_4_split_goal_2: "vc.solver_entail_wit_4_split_goal_2"
  apply (intro allI)
  apply (intro impI)
  subgoal premises p for left right n m seen i
  proof -
    have eq: "i = n" using p(1,11) by linarith
    show ?thesis using p(15) by (simp only: eq)
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_3: "vc.solver_entail_wit_4_split_goal_3"
  apply (intro allI)
  apply (intro impI)
  subgoal premises p for left right n m seen i
  proof -
    have eq: "i = n" using p(1,11) by linarith
    show ?thesis using p(14) by (simp only: eq)
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_4: "vc.solver_entail_wit_4_split_goal_4"
  by simp
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_5: "vc.solver_entail_wit_4_split_goal_5"
  by simp
*)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_6: "vc.solver_entail_wit_4_split_goal_6"
  by simp
*)

lemma proof_of_solver_entail_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_1"
  unfolding selected_size_char
  by (rule disjI2, rule proof_of_solver_entail_wit_1_split_goal_spatial[unfolded selected_size_char])

lemma proof_of_solver_entail_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_2"
  unfolding selected_size_char
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for left right a_pre n_pre b_pre m_pre retval
  proof -
  have N: "0 \<le> n_pre" using H by linarith
  show ?thesis
  apply (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  apply (intro allI impI)
  apply (rule exI[where x="ArrayLibCore.repeat_Z (0::int) 1001"])
  using H N
  by (auto simp: ArrayLibCore.repeat_Z_def Znth_def Zlength_def
    mult_1_right intro: rotate__common_subsequence[OF FunAssertion.SL.join_comm FunAssertion.SL.join_assoc, THEN subsetD])
  qed
  done

lemma proof_of_solver_entail_wit_3 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5
  proof -
    note S0 = proof_of_solver_entail_wit_3_split_goal_1[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    note S1 = proof_of_solver_entail_wit_3_split_goal_2[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    note S2 = proof_of_solver_entail_wit_3_split_goal_3[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    note S3 = proof_of_solver_entail_wit_3_split_goal_4[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    show ?thesis using S0 S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_4 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5
  proof -
    note S0 = proof_of_solver_entail_wit_4_split_goal_1[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    note S1 = proof_of_solver_entail_wit_4_split_goal_2[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    note S2 = proof_of_solver_entail_wit_4_split_goal_3[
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
      THEN mp[OF _ H(9)],
      THEN mp[OF _ H(10)],
      THEN mp[OF _ H(11)],
      THEN mp[OF _ H(12)],
      THEN mp[OF _ H(13)],
      THEN mp[OF _ H(14)],
      THEN mp[OF _ H(15)]]
    show ?thesis using S0 S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_return_wit_1 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (intro allI impI)
  subgoal premises H for left right a n b m seen j
  proof -
    have J: "j = m" using H(1,11) by linarith
    have N: "\<not>(\<exists>c. CommonNonempty left right c)"
      apply (rule no_common_from_seen__common_subsequence[where seen=seen])
      using H(6,7,14,16) J by auto
    have S: "Spec left right None" unfolding Spec_def using N by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using S by (blast 6)
  qed
  done

lemma proof_of_solver_return_wit_2 [P002_1382A_common_subsequence_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (intro allI impI)
  subgoal premises H for left right a n b m seen j
  proof -
    have R: "1 \<le> Znth j right 0 \<and> Znth j right 0 \<le> 1000"
      using H(1,9,10) by (blast 6)
    have V: "0 \<le> Znth j right 0 \<and> Znth j right 0 < 1001" using R by linarith
    have One: "Znth (Znth j right 0) seen 0 = 1" using H(13,17) V by (blast 6)
    obtain i where I: "0 \<le> i" "i < n" "Znth i left 0 = Znth j right 0"
      using H(15) V One by (blast 6)
    have S: "Spec left right (Some [Znth j right 0])"
      apply (rule singleton_minimum__common_subsequence[where i=i and j=j])
      using I H(6,7,1,10) by auto
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.sepcon_def
      apply (simp only: mem_Collect_eq)
      apply (intro allI impI)
      apply (elim exE conjE)
      subgoal premises P for h h1 h2
      proof -
        have J: "FunAssertion.SL.join h2 h1 h"
          using P(1) by (rule FunAssertion.SL.join_comm)
        show ?thesis
          apply (rule disjI2)
          apply (rule exI[where x="Some [Znth j right 0]"])
          apply (intro conjI)
            apply (rule S)
           apply (rule refl)
          apply (rule exI[where x=h2])
          apply (rule exI[where x=h1])
          using J P(2,3) by (blast 6)
      qed
      done
  qed
  done

end

end
