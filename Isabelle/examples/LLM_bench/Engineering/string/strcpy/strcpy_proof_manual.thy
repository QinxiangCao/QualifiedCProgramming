theory strcpy_proof_manual
  imports strcpy_goal strcpy_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcpy_goal.strcpy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_strcpy_entail_wit_1_split_goal_1: "vc.strcpy_entail_wit_1_split_goal_1"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcpy_entail_wit_1_split_goal_2: "vc.strcpy_entail_wit_1_split_goal_2"
  by (simp add: Positional.sublist_def)

lemma proof_of_strcpy_entail_wit_2_split_goal_1: "vc.strcpy_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for src i
  proof -
    have "i < Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(4,5,1)])
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strcpy_entail_wit_2_split_goal_2: "vc.strcpy_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h
    by (rule Stdlib_StringLib.strncpy_sublist_succ[OF h(1,4,5)])
  done

lemma proof_of_strcpy_return_wit_1_split_goal_spatial: "vc.strcpy_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for src dest i
  proof -
    have idx: "i = Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_zero_index_eq_length[OF h(2,4,5,1)])
    have empty: "CharArray.undef_seg dest (i+1) (i+1) = emp"
      using CharArray.undef_seg_empty[of dest "i+1"]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by auto
    have prefix: "Positional.sublist 0 i src @ [0] = Stdlib_StringLib.c_string src"
      using idx unfolding Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
      by (simp only: sublist_self)
    show ?thesis
      unfolding idx[symmetric] prefix empty
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
          DerivedNamesSig.emp_def dest: FunAssertion.SL.unit_spec)
  qed
  done

lemma proof_of_strncpy_entail_wit_1_split_goal_1: "vc.strncpy_entail_wit_1_split_goal_1"
  by (simp add: Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncpy_entail_wit_1_split_goal_2: "vc.strncpy_entail_wit_1_split_goal_2"
  by (simp add: Positional.sublist_def)

lemma proof_of_strncpy_entail_wit_2_split_goal_1: "vc.strncpy_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for src n i
  proof -
    have "i < Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(6,8,1)])
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strncpy_entail_wit_2_split_goal_2: "vc.strncpy_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h
    by (rule Stdlib_StringLib.strncpy_sublist_succ[OF h(1,6,8)])
  done

lemma proof_of_strncpy_entail_wit_3_1_split_goal_1: "vc.strncpy_entail_wit_3_1_split_goal_1"
  unfolding Stdlib_StringLib.strncpy_content_def
  by auto

lemma proof_of_strncpy_entail_wit_3_2_split_goal_1: "vc.strncpy_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    by (rule Stdlib_StringLib.strncpy_c_string_zero_ge_length; fact h)
  done

lemma proof_of_strncpy_entail_wit_3_2_split_goal_2: "vc.strncpy_entail_wit_3_2_split_goal_2"
  unfolding Stdlib_StringLib.strncpy_content_def
  by auto

lemma proof_of_strncpy_entail_wit_4_split_goal_1: "vc.strncpy_entail_wit_4_split_goal_1"
  by (auto intro: Stdlib_StringLib.strncpy_content_pad_zero_step)

lemma proof_of_strcpy_entail_wit_1 [strcpy_goal_vc_proofs]: "vc.strcpy_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src
  proof -
    have p: "0 <= Stdlib_StringLib.string_length src"
      by (rule proof_of_strcpy_entail_wit_1_split_goal_1[rule_format, OF h])
    have q: "Positional.sublist 0 0 src = []"
      by (rule proof_of_strcpy_entail_wit_1_split_goal_2[rule_format, OF h])
    show ?thesis using p q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strcpy_entail_wit_2 [strcpy_goal_vc_proofs]: "vc.strcpy_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src i
  proof -
    have p: "i + 1 <= Stdlib_StringLib.string_length src"
      by (rule proof_of_strcpy_entail_wit_2_split_goal_1[rule_format, OF h])
    have q: "Positional.sublist 0 i src @ [Znth i (Stdlib_StringLib.c_string src) 0] = Positional.sublist 0 (i+1) src"
      by (rule proof_of_strcpy_entail_wit_2_split_goal_2[rule_format, OF h])
    show ?thesis using p q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strcpy_return_wit_1 [strcpy_goal_vc_proofs]: "vc.strcpy_return_wit_1"
  apply (rule disjI2)
  using proof_of_strcpy_return_wit_1_split_goal_spatial
  by assumption

lemma proof_of_strncpy_entail_wit_1 [strcpy_goal_vc_proofs]: "vc.strncpy_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src n
  proof -
    have p: "0 <= Stdlib_StringLib.string_length src"
      by (rule proof_of_strncpy_entail_wit_1_split_goal_1[rule_format, OF h])
    have q: "Positional.sublist 0 0 src = []"
      by (rule proof_of_strncpy_entail_wit_1_split_goal_2[rule_format, OF h])
    show ?thesis using p q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strncpy_entail_wit_2 [strcpy_goal_vc_proofs]: "vc.strncpy_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src n i
  proof -
    have p: "i + 1 <= Stdlib_StringLib.string_length src"
      by (rule proof_of_strncpy_entail_wit_2_split_goal_1[rule_format, OF h])
    have q: "Positional.sublist 0 i src @ [Znth i (Stdlib_StringLib.c_string src) 0] = Positional.sublist 0 (i+1) src"
      by (rule proof_of_strncpy_entail_wit_2_split_goal_2[rule_format, OF h])
    show ?thesis using p q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strncpy_entail_wit_3_1 [strcpy_goal_vc_proofs]: "vc.strncpy_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src n i
  proof -
    have content: "Stdlib_StringLib.strncpy_content src i (Positional.sublist 0 i src)"
      by (rule proof_of_strncpy_entail_wit_3_1_split_goal_1[rule_format]; fact h)
    show ?thesis using content
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strncpy_entail_wit_3_2 [strcpy_goal_vc_proofs]: "vc.strncpy_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src n i
  proof -
    have bound: "Stdlib_StringLib.string_length src <= i"
      by (rule proof_of_strncpy_entail_wit_3_2_split_goal_1[rule_format (no_asm)]; fact h)
    have content: "Stdlib_StringLib.strncpy_content src i (Positional.sublist 0 i src)"
      by (rule proof_of_strncpy_entail_wit_3_2_split_goal_2[rule_format]; fact h)
    show ?thesis using bound content
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strncpy_entail_wit_4 [strcpy_goal_vc_proofs]: "vc.strncpy_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src n out i
  proof -
    have content: "Stdlib_StringLib.strncpy_content src (i + 1) (out @ [0])"
      by (rule proof_of_strncpy_entail_wit_4_split_goal_1[rule_format (no_asm)]; fact h)
    show ?thesis using content
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_strncpy_return_wit_1 [strcpy_goal_vc_proofs]: "vc.strncpy_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for src dest n out i
  proof -
    have idx: "i = n" using h(1,6) by linarith
    show ?thesis
      unfolding idx DerivedNamesSig.derivable1_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      using h(7) idx by auto
  qed
  done

end

end
