theory strlen_proof_manual
  imports strlen_goal strlen_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strlen_goal.strlen_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strlen_entail_wit_1_split_goal_1: "vc.strlen_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_strlen_entail_wit_1_split_goal_2: "vc.strlen_entail_wit_1_split_goal_2"
  by (simp add: Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def)

lemma proof_of_strlen_entail_wit_2_split_goal_1: "vc.strlen_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for str i k
  proof -
    have low: "0 \<le> i" by (fact h(4))
    have top: "i \<le> Stdlib_StringLib.string_length str"
      using h(5) by (simp add: Stdlib_StringLib.string_length_def StringLibSig.string_length_def)
    have nz: "Znth i (Stdlib_StringLib.c_string str) 0 \<noteq> 0"
      using h(1) by (simp add: Stdlib_StringLib.c_string_def StringLibSig.c_string_def)
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF low top nz])
    have current: "Znth i str 0 \<noteq> 0"
      using Stdlib_StringLib.c_string_Znth_inside[OF low lt, where d=0] h(1)
      by (simp add: Stdlib_StringLib.c_string_def StringLibSig.c_string_def)
    have h_cases: "k < i \<or> k = i" using h(7) by linarith
    show ?thesis using h(6,7) current h_cases by blast
  qed
  done

lemma proof_of_strlen_entail_wit_2_split_goal_2: "vc.strlen_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for str i
  proof -
    have low: "0 \<le> i" by (fact H(4))
    have top: "i \<le> Stdlib_StringLib.string_length str"
      using H(5)
      by (simp add: Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def)
    have nz: "Znth i (Stdlib_StringLib.c_string str) 0 \<noteq> 0"
      using H(1) by (simp add: Stdlib_StringLib.c_string_def StringLibSig.c_string_def)
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF low top nz])
    show ?thesis
      using lt
      unfolding Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def
      by linarith
  qed
  done

lemma proof_of_strlen_return_wit_1_split_goal_1: "vc.strlen_return_wit_1_split_goal_1"
  unfolding Stdlib_StringLib.c_string_def StringLibSig.c_string_def
    Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def
  by (intro allI impI;
      rule Stdlib_StringLib.c_string_zero_index_eq_length
        [unfolded Stdlib_StringLib.c_string_def Stdlib_StringLib.string_length_def Zlength_def];
      assumption)

lemma proof_of_strlen_entail_wit_1 [strlen_goal_vc_proofs]: "vc.strlen_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for str
    using proof_of_strlen_entail_wit_1_split_goal_1
      [THEN spec, THEN mp, OF H(1), THEN mp, OF H(2)]
      proof_of_strlen_entail_wit_1_split_goal_2
      [rule_format (no_asm), OF H(1) H(2)]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_strlen_entail_wit_2 [strlen_goal_vc_proofs]: "vc.strlen_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for str i
  proof -
    have prefix: "\<forall>k. 0 \<le> k \<and> k < i + 1 \<longrightarrow> Znth k str 0 \<noteq> 0"
      using proof_of_strlen_entail_wit_2_split_goal_1[rule_format (no_asm), OF H] by blast
    note bound = proof_of_strlen_entail_wit_2_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using prefix bound
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_strlen_return_wit_1 [strlen_goal_vc_proofs]: "vc.strlen_return_wit_1"
  unfolding Stdlib_StringLib.c_string_def StringLibSig.c_string_def
    Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for str i
  proof -
    note h_split = proof_of_strlen_return_wit_1_split_goal_1
      [unfolded Stdlib_StringLib.c_string_def StringLibSig.c_string_def
        Stdlib_StringLib.string_length_def StringLibSig.string_length_def Zlength_def,
       THEN spec, of str, THEN spec, of i,
       THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
       THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6)]
    show ?thesis using h_split
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

end

end
