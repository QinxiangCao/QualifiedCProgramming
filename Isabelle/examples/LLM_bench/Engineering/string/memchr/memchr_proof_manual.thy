theory memchr_proof_manual
  imports memchr_goal memchr_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: memchr_goal.memchr_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size memchr_c_program.ProgramCEnv FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_memchr_entail_wit_1_split_goal_1: "vc.memchr_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_memchr_return_wit_1_split_goal_1: "vc.memchr_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for bs s c n i
  proof -
    have eq: "i = n" using h(1,9) by linarith
    show ?thesis
      unfolding Stdlib_StringLib.memchr_result_def
      apply (rule disjI2)
      using h(10) eq by simp
  qed
  done

lemma proof_of_memchr_return_wit_2_split_goal_1: "vc.memchr_return_wit_2_split_goal_1"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for bs s c n i
  proof -
    show ?thesis
      unfolding Stdlib_StringLib.memchr_result_def
      apply (rule disjI1)
      apply (rule exI[where x=i])
      using h(1,2,9,11)
      by (simp add: mult_1_right)
  qed
  done

lemma proof_of_memchr_entail_wit_1 [memchr_goal_vc_proofs]: "vc.memchr_entail_wit_1"
  proof -
  show ?thesis
    apply (rule disjI2)
    apply (intro allI impI)
    subgoal premises h for bs c n
    proof -
      note result = proof_of_memchr_entail_wit_1_split_goal_1
        [THEN spec[where x=bs], THEN spec[where x=c],
         THEN spec[where x=n], rule_format (no_asm), OF h]
      show ?thesis using result
        by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
            DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
    qed
    done
qed

lemma proof_of_memchr_return_wit_1 [memchr_goal_vc_proofs]: "vc.memchr_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bs s c n i
  proof -
    note result = proof_of_memchr_return_wit_1_split_goal_1
      [THEN spec[where x=bs], THEN spec[where x=s],
       THEN spec[where x=c], THEN spec[where x=n],
       THEN spec[where x=i], rule_format (no_asm), OF h]
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_memchr_return_wit_2 [memchr_goal_vc_proofs]: "vc.memchr_return_wit_2"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bs s c n i
  proof -
    note result = proof_of_memchr_return_wit_2_split_goal_1[unfolded selected_size_char,
       THEN spec[where x=bs], THEN spec[where x=s],
       THEN spec[where x=c], THEN spec[where x=n],
       THEN spec[where x=i], rule_format (no_asm), OF h]
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

end

end
