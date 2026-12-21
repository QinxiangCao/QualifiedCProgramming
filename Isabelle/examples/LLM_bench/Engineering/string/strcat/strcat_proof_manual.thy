theory strcat_proof_manual
  imports strcat_goal strcat_proof_auto "Strategy_string.string_strategy_proof"

  strcat_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: strcat_goal.strcat_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size strcat_c_program.ProgramCEnv FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_strcat_safety_wit_3_split_goal_1: "vc.strcat_safety_wit_3_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq)
  apply (intro allI impI)
  subgoal premises h for dst_str src_str dest_pre src_pre i m
    using h Stdlib_StringLib.string_length_nonneg[of src_str]
    by linarith
  done

lemma proof_of_strcat_safety_wit_3_split_goal_2: "vc.strcat_safety_wit_3_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (simp only: mem_Collect_eq; intro allI impI; linarith)

lemma proof_of_strcat_safety_wit_8_split_goal_1: "vc.strcat_safety_wit_8_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  apply (simp only: mem_Collect_eq)
  apply (intro allI impI)
  subgoal premises h for dst_str src_str dest_pre src_pre i j m
    using h Stdlib_StringLib.string_length_nonneg[of dst_str]
    by linarith
  done

lemma proof_of_strcat_safety_wit_8_split_goal_2: "vc.strcat_safety_wit_8_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (simp only: mem_Collect_eq; intro allI impI; linarith)

lemma proof_of_strcat_entail_wit_1_split_goal_1: "vc.strcat_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_strcat_entail_wit_1_split_goal_2: "vc.strcat_entail_wit_1_split_goal_2"
  by (intro allI impI; rule Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcat_entail_wit_2_split_goal_1: "vc.strcat_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for str src i k
  proof (cases "k = i")
    case True
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF H(5,6,1)])
    show ?thesis using H(1) True Stdlib_StringLib.c_string_Znth_inside[OF H(5) lt, where d=0] by simp
  next
    case False
    have B: "0 \<le> k \<and> k < i" using H(8) False by linarith
    show ?thesis by (rule H(7)[THEN spec, THEN mp, OF B])
  qed
  done

lemma proof_of_strcat_entail_wit_2_split_goal_2: "vc.strcat_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for dst src i
  proof -
    have "i < Stdlib_StringLib.string_length dst"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strcat_entail_wit_3_split_goal_1: "vc.strcat_entail_wit_3_split_goal_1"
  by (auto simp:  DerivedNamesSig.derivable1_def
      DerivedNamesSig.coq_prop_def Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strcat_entail_wit_3_split_goal_2: "vc.strcat_entail_wit_3_split_goal_2"
  unfolding  DerivedNamesSig.derivable1_def
    DerivedNamesSig.coq_prop_def mem_Collect_eq
  by (intro allI impI; rule Stdlib_StringLib.c_string_zero_index_eq_length; assumption)

lemma proof_of_strcat_entail_wit_3_split_goal_3: "vc.strcat_entail_wit_3_split_goal_3"
  by (simp add:  DerivedNamesSig.derivable1_def
      DerivedNamesSig.coq_prop_def Stdlib_StringLib.c_string_Znth_terminator)

lemma proof_of_strcat_entail_wit_3_split_goal_spatial: "vc.strcat_entail_wit_3_split_goal_spatial"
  by (simp add:  DerivedNamesSig.derivable1_def
      Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
      Positional.sublist_def ArrayLibCore.ArrayLib_Operations_Internal.missing_i_def
      ArrayLibCore.ArrayLib_Operations_Internal.full_def
      CommonAssertion.SimpleC_Store_Operations.store_array_def
      missing_last_zero__strcat Zlength_def)

lemma proof_of_strcat_entail_wit_4_split_goal_1: "vc.strcat_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(6,7,1)])
  done

lemma proof_of_strcat_entail_wit_5_split_goal_spatial: "vc.strcat_entail_wit_5_split_goal_spatial"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for dst src dest i j
  proof -
    have bound: "j < Zlength src" using h(6)
      by (simp add: Stdlib_StringLib.string_length_def)
    have len: "Zlength ((dst @ sublist 0 j src) @ [Znth j (Stdlib_StringLib.c_string src) 0]) =
        Stdlib_StringLib.string_length dst + (j+1)"
      using Zlength_sublist0[of j src] h(5) bound
      by (simp add: Stdlib_StringLib.string_length_def)
    have eq: "(dst @ sublist 0 j src) @ [Znth j (Stdlib_StringLib.c_string src) 0] =
        dst @ sublist 0 (j+1) src"
      using Stdlib_StringLib.helper_sublist_snoc_Z[OF h(5) bound, of 0]
        Stdlib_StringLib.c_string_Znth_inside[OF h(5) h(6), of 0]
      by (simp add: append_assoc)
    let ?xs = "(dst @ sublist 0 j src) @ [Znth j (Stdlib_StringLib.c_string src) 0]"
    have pre: "sublist 0 (Zlength xs0) (xs0@[0]) = xs0" for xs0 :: "int list"
      by (simp add: Positional.sublist_def Zlength_def take_append)
    have split_rule: "DerivedNamesSig.derivable1
        (CharArray.full p (Zlength xs0+1) (xs0@[0]))
        ((DerivedNamesSig.sepcon FunAssertion.SL.join) (CharArray.full p (Zlength xs0) xs0)
          (store_char (p + Zlength xs0) 0))"
      for xs0 :: "int list" and p
    proof -
      have nonneg: "0 <= Zlength xs0" by (simp add: Zlength_def)
      show ?thesis
        using CharArray.full_split_to_full[OF nonneg, of "Zlength xs0+1" p "xs0@[0]"]
        by (simp add: pre[unfolded Zlength_def]
            Stdlib_StringLib.helper_sublist_app_last_Z[unfolded Zlength_def]
            rules.stdlib_char_singleton StoreCharAsElement_Internal.sizeA_def
            mult_1_right)
    qed
    have split: "DerivedNamesSig.derivable1
        (CharArray.full dest (Zlength ?xs+1) (?xs@[0]))
        ((DerivedNamesSig.sepcon FunAssertion.SL.join) (CharArray.full dest (Zlength ?xs) ?xs)
          (store_char (dest + Zlength ?xs) 0))"
      by (rule split_rule)
    show ?thesis using split[unfolded len]
      by (simp only: eq add.assoc mult_1_right)
  qed
  done

lemma proof_of_strcat_return_wit_1_split_goal_spatial: "vc.strcat_return_wit_1_split_goal_spatial"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for dst src dest i j
  proof -
    have idx: "j = Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_zero_index_eq_length[OF h(3,6,7,1)])
    have prefix: "Positional.sublist 0 j src = src"
      using idx unfolding Stdlib_StringLib.string_length_def by (rule sublist_self)
    have empty: "CharArray.undef_seg dest (Stdlib_StringLib.string_length dst+j+1)
        (Stdlib_StringLib.string_length dst+Stdlib_StringLib.string_length src+1) = (DerivedNamesSig.emp FunAssertion.SL.is_unit)"
      using CharArray.undef_seg_empty[of dest "Stdlib_StringLib.string_length dst+j+1"] idx
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def by auto
    have nonneg: "0 <= Stdlib_StringLib.string_length dst+j"
      using Stdlib_StringLib.string_length_nonneg[of dst] h(6) by linarith
    have merge: "DerivedNamesSig.derivable1
      ((DerivedNamesSig.sepcon FunAssertion.SL.join) (CharArray.full dest (Stdlib_StringLib.string_length dst+j) (dst@src))
        (store_char (dest+(Stdlib_StringLib.string_length dst+j)) 0))
      (CharArray.full dest (Stdlib_StringLib.string_length dst+j+1) ((dst@src)@[0]))"
      using rules.helper_chararray_full_snoc[OF nonneg, where p=dest and l="dst@src" and a=0]
      by (simp add: mult_1_right)
    have unit: "(DerivedNamesSig.sepcon FunAssertion.SL.join)
      ((DerivedNamesSig.sepcon FunAssertion.SL.join) (CharArray.full dest (Stdlib_StringLib.string_length dst+j) (dst@src))
        (store_char (dest+(Stdlib_StringLib.string_length dst+j)) 0))
      (DerivedNamesSig.emp FunAssertion.SL.is_unit) =
      (DerivedNamesSig.sepcon FunAssertion.SL.join) (CharArray.full dest (Stdlib_StringLib.string_length dst+j) (dst@src))
        (store_char (dest+(Stdlib_StringLib.string_length dst+j)) 0)"
      using SimpleCSeparationLogic.source_function_memory.derivable1_sepcon_emp_l SimpleCSeparationLogic.source_function_memory.derivable1_sepcon_emp_r
      unfolding DerivedNamesSig.derivable1_def by auto
    show ?thesis
      apply (simp only: mult_1_right)
      apply (subst prefix)
      apply (subst empty)
      apply (subst unit)
      using merge idx
      by (simp add: Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
          mult_1_right)
  qed
  done

lemma proof_of_strncat_entail_wit_1_split_goal_1: "vc.strncat_entail_wit_1_split_goal_1"
  by auto

lemma proof_of_strncat_entail_wit_1_split_goal_2: "vc.strncat_entail_wit_1_split_goal_2"
  by (intro allI impI; rule Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncat_entail_wit_2_split_goal_1: "vc.strncat_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for str src n i k
  proof (cases "k = i")
    case True
    have lt: "i < Stdlib_StringLib.string_length str"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF H(7,8,1)])
    show ?thesis using H(1) True Stdlib_StringLib.c_string_Znth_inside[OF H(7) lt, where d=0] by simp
  next
    case False
    have B: "0 \<le> k \<and> k < i" using H(10) False by linarith
    show ?thesis by (rule H(9)[THEN spec, THEN mp, OF B])
  qed
  done

lemma proof_of_strncat_entail_wit_2_split_goal_2: "vc.strncat_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for dst src n i
  proof -
    have "i < Stdlib_StringLib.string_length dst"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt; fact h)
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strncat_entail_wit_3_split_goal_1: "vc.strncat_entail_wit_3_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq
  by (intro allI impI; rule Stdlib_StringLib.string_length_nonneg)

lemma proof_of_strncat_entail_wit_3_split_goal_2: "vc.strncat_entail_wit_3_split_goal_2"
  unfolding  DerivedNamesSig.derivable1_def
    DerivedNamesSig.coq_prop_def mem_Collect_eq
  by (intro allI impI; rule Stdlib_StringLib.c_string_zero_index_eq_length; assumption)

lemma proof_of_strncat_entail_wit_3_split_goal_3: "vc.strncat_entail_wit_3_split_goal_3"
  by (simp add: DerivedNamesSig.derivable1_def
      DerivedNamesSig.coq_prop_def Stdlib_StringLib.c_string_Znth_terminator)

lemma proof_of_strncat_entail_wit_3_split_goal_spatial: "vc.strncat_entail_wit_3_split_goal_spatial"
  by (simp add: DerivedNamesSig.derivable1_def
      Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
      Positional.sublist_def ArrayLibCore.ArrayLib_Operations_Internal.missing_i_def
      ArrayLibCore.ArrayLib_Operations_Internal.full_def
      CommonAssertion.SimpleC_Store_Operations.store_array_def
      missing_last_zero__strncat Zlength_def)

lemma proof_of_strncat_entail_wit_4_split_goal_1: "vc.strncat_entail_wit_4_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq
  apply (intro allI impI)
  subgoal premises h for dst src dest n i j m
  proof -
    have "j < Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(9,11,1)])
    then show ?thesis by linarith
  qed
  done

lemma proof_of_strncat_entail_wit_4_split_goal_spatial: "vc.strncat_entail_wit_4_split_goal_spatial"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for dst src dest n i j
  proof -
    have lt: "j < Stdlib_StringLib.string_length src"
      by (rule Stdlib_StringLib.c_string_nonzero_index_lt[OF h(9,11,1)])
    have bound: "j < Zlength src" using lt
      by (simp add: Stdlib_StringLib.string_length_def)
    let ?xs = "(dst @ sublist 0 j src) @ [Znth j (Stdlib_StringLib.c_string src) 0]"
    have len: "Zlength ?xs = Stdlib_StringLib.string_length dst + (j+1)"
      using Zlength_sublist0[OF h(9), of src] bound
      by (simp add: Stdlib_StringLib.string_length_def)
    have eq: "?xs = dst @ sublist 0 (j+1) src"
      using Stdlib_StringLib.helper_sublist_snoc_Z[OF h(9) bound, of 0]
        Stdlib_StringLib.c_string_Znth_inside[OF h(9) lt, of 0]
      by (simp add: append_assoc)
    have nonneg: "0 <= Zlength ?xs" by (simp add: Zlength_def)
    have step: "Zlength ?xs < Zlength ?xs+1" by simp
    note split = rules.CharArray.full_split_to_missing_i[OF nonneg step,
      where x=dest and xs="?xs@[0]" and d=0]
    have missing: "CharArray.missing_i dest (Zlength ?xs) 0 (Zlength ?xs+1) (?xs@[0]) =
        CharArray.full dest (Zlength ?xs) ?xs"
      unfolding ArrayLibCore.ArrayLib_Operations_Internal.missing_i_def
        ArrayLibCore.ArrayLib_Operations_Internal.full_def CommonAssertion.SimpleC_Store_Operations.store_array_def Zlength_def
      by (rule missing_last_zero__strncat)
    have zero: "Znth (Zlength ?xs) (?xs@[0]) 0 = 0"
      using Stdlib_StringLib.c_string_Znth_terminator[where str="?xs" and d=0]
      by (simp add: Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def)
    have exposed: "DerivedNamesSig.derivable1
        (CharArray.full dest (Zlength ?xs+1) (?xs@[0]))
        (DerivedNamesSig.sepcon FunAssertion.SL.join (store_char (dest+Zlength ?xs) 0)
          (CharArray.full dest (Zlength ?xs) ?xs))"
      using split
      by (simp only: missing zero ArrayLib.StoreCharAsElement_Internal.cell_def StoreCharAsElement_Internal.sizeA_def
          mult_1_right)
    have swap: "DerivedNamesSig.sepcon FunAssertion.SL.join P Q =
        DerivedNamesSig.sepcon FunAssertion.SL.join Q P" for P Q
      unfolding DerivedNamesSig.sepcon_def
      by (rule set_eqI; auto intro: FunAssertion.SL.join_comm)
    show ?thesis
      using exposed[unfolded len] by (simp only: eq add.assoc mult_1_right swap)
  qed
  done

lemma proof_of_strcat_safety_wit_3 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst_str src_str dest_pre src_pre i
  proof -
    note upper = proof_of_strcat_safety_wit_3_split_goal_1
      [ rule_format (no_asm),
       where src=src_pre and dest=dest_pre and src_str=src_str and dst_str=dst_str and i=i]
    note lower = proof_of_strcat_safety_wit_3_split_goal_2
      [ rule_format (no_asm),
       where src=src_pre and dest=dest_pre and src_str=src_str and dst_str=dst_str and i=i]
    show ?thesis using upper[OF h] lower[OF h]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strcat_safety_wit_8 [strcat_goal_vc_proofs]: "vc.strcat_safety_wit_8"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst_str src_str dest_pre src_pre i j
  proof -
    note upper = proof_of_strcat_safety_wit_8_split_goal_1
      [ rule_format (no_asm),
       where src=src_pre and dest=dest_pre and src_str=src_str and dst_str=dst_str and i=i and j=j]
    note lower = proof_of_strcat_safety_wit_8_split_goal_2
      [ rule_format (no_asm),
       where src=src_pre and dest=dest_pre and src_str=src_str and dst_str=dst_str and i=i and j=j]
    show ?thesis using upper[OF h] lower[OF h]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_strcat_entail_wit_1 [strcat_goal_vc_proofs]: "vc.strcat_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst src
  proof -
    have prefix: "\<forall>k::int. 0 \<le> k \<and> k < 0 \<longrightarrow> Znth k dst 0 \<noteq> 0"
      apply (intro allI impI)
      apply (rule proof_of_strcat_entail_wit_1_split_goal_1[ rule_format (no_asm), where src_str=src and dst_str=dst])
      using h by auto
    have bound: "0 \<le> Stdlib_StringLib.string_length dst"
      by (rule proof_of_strcat_entail_wit_1_split_goal_2[ rule_format (no_asm), where src_str=src and dst_str=dst]; fact h)
    show ?thesis using prefix bound
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

lemma proof_of_strcat_entail_wit_2 [strcat_goal_vc_proofs]: "vc.strcat_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_strcat_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    note S1 = proof_of_strcat_entail_wit_2_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_strcat_entail_wit_3 [strcat_goal_vc_proofs]: "vc.strcat_entail_wit_3"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst src dest i
  proof -
    note s1 = proof_of_strcat_entail_wit_3_split_goal_1
      [ THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=i]]
    note f1 = s1[rule_format (no_asm), OF h]
    note s2 = proof_of_strcat_entail_wit_3_split_goal_2
      [ THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=i]]
    note f2 = s2[rule_format (no_asm), OF h]
    note s3 = proof_of_strcat_entail_wit_3_split_goal_3
      [ THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=i]]
    note f3 = s3[rule_format (no_asm), OF h]
    note s4 = proof_of_strcat_entail_wit_3_split_goal_spatial
      [ THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=i]]
    note f4 = s4[rule_format (no_asm), OF h]
    show ?thesis using f1 f2 f3 f4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by (blast 6)
  qed
  done

lemma proof_of_strcat_entail_wit_4 [strcat_goal_vc_proofs]: "vc.strcat_entail_wit_4"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst_str src_str i j
  proof -
    note bound = proof_of_strcat_entail_wit_4_split_goal_1
      [ rule_format (no_asm),
       where src_str=src_str and dst_str=dst_str and j=j and i=i]
    show ?thesis using bound[OF h]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by auto
  qed
  done

lemma proof_of_strcat_entail_wit_5 [strcat_goal_vc_proofs]: "vc.strcat_entail_wit_5"
  unfolding selected_size_char
  apply (rule disjI2)
  using proof_of_strcat_entail_wit_5_split_goal_spatial[unfolded selected_size_char]
  by assumption

lemma proof_of_strcat_return_wit_1 [strcat_goal_vc_proofs]: "vc.strcat_return_wit_1"
  unfolding selected_size_char
  apply (rule disjI2)
  using proof_of_strcat_return_wit_1_split_goal_spatial[unfolded selected_size_char]

  by assumption

lemma proof_of_strncat_entail_wit_1 [strcat_goal_vc_proofs]: "vc.strncat_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst src n
  proof -
    have prefix: "\<forall>k::int. 0 \<le> k \<and> k < 0 \<longrightarrow> Znth k dst 0 \<noteq> 0"
      apply (intro allI impI)
      apply (rule proof_of_strncat_entail_wit_1_split_goal_1[rule_format (no_asm), where n=n and src_str=src and dst_str=dst])
      using h by auto
    have bound: "0 \<le> Stdlib_StringLib.string_length dst"
      by (rule proof_of_strncat_entail_wit_1_split_goal_2[rule_format (no_asm), where n=n and src_str=src and dst_str=dst]; fact h)
    show ?thesis using prefix bound
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def mem_Collect_eq)
  qed
  done

lemma proof_of_strncat_entail_wit_2 [strcat_goal_vc_proofs]: "vc.strncat_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_strncat_entail_wit_2_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)],
      THEN mp[OF _ H(4)],
      THEN mp[OF _ H(5)],
      THEN mp[OF _ H(6)],
      THEN mp[OF _ H(7)],
      THEN mp[OF _ H(8)],
      THEN mp[OF _ H(9)]]
    note S1 = proof_of_strncat_entail_wit_2_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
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

lemma proof_of_strncat_entail_wit_3 [strcat_goal_vc_proofs]: "vc.strncat_entail_wit_3"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst src dest n i
  proof -
    note s1 = proof_of_strncat_entail_wit_3_split_goal_1
      [THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=n], THEN spec[where x=i]]
    note f1 = s1[rule_format (no_asm), OF h]
    note s2 = proof_of_strncat_entail_wit_3_split_goal_2
      [THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=n], THEN spec[where x=i]]
    note f2 = s2[rule_format (no_asm), OF h]
    note s3 = proof_of_strncat_entail_wit_3_split_goal_3
      [THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=n], THEN spec[where x=i]]
    note f3 = s3[rule_format (no_asm), OF h]
    note s4 = proof_of_strncat_entail_wit_3_split_goal_spatial
      [THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest], THEN spec[where x=n], THEN spec[where x=i]]
    note f4 = s4[rule_format (no_asm), OF h]
    show ?thesis using f1 f2 f3 f4
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by (blast 6)
  qed
  done

lemma proof_of_strncat_entail_wit_4 [strcat_goal_vc_proofs]: "vc.strncat_entail_wit_4"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for dst src dest n i j
  proof -
    note bound = proof_of_strncat_entail_wit_4_split_goal_1
      [THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest],
       THEN spec[where x=n], THEN spec[where x=i], THEN spec[where x=j], rule_format (no_asm), OF h]
    note spatial = proof_of_strncat_entail_wit_4_split_goal_spatial[unfolded selected_size_char,
       THEN spec[where x=dst], THEN spec[where x=src], THEN spec[where x=dest],
       THEN spec[where x=n], THEN spec[where x=i], THEN spec[where x=j], rule_format (no_asm), OF h]
    show ?thesis using bound spatial
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (blast 6)
  qed
  done

lemma proof_of_strncat_return_wit_1 [strcat_goal_vc_proofs]: "vc.strncat_return_wit_1"
  unfolding selected_size_char
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for ds ss dest src n i j
  proof -
    have idx: "j = n" using h(1,9) by linarith
    let ?out = "ds @ Positional.sublist 0 n ss"
    have bound: "n <= Stdlib_StringLib.string_length ss" using h(10) idx by simp
    have len: "Stdlib_StringLib.string_length ?out = Stdlib_StringLib.string_length ds+n"
      unfolding Stdlib_StringLib.string_length_def
      using Zlength_sublist0[OF h(4) bound[unfolded Stdlib_StringLib.string_length_def]] by simp
    have content: "Stdlib_StringLib.strncat_result ds ss n ?out"
      using h(4) bound sublist_self[of n ss]
      unfolding Stdlib_StringLib.strncat_result_def Stdlib_StringLib.string_length_def by (cases "n = Zlength ss") auto
    have nonneg: "0 <= Stdlib_StringLib.string_length ds+n"
      using Stdlib_StringLib.string_length_nonneg[of ds] h(4) by linarith
    have merge: "DerivedNamesSig.derivable1
      (DerivedNamesSig.sepcon FunAssertion.SL.join (CharArray.full dest (Stdlib_StringLib.string_length ds+n) ?out)
        (store_char (dest+(Stdlib_StringLib.string_length ds+n)) 0))
      (Stdlib_StringLib.store_string CharArray.full dest ?out)"
      unfolding Stdlib_StringLib.store_string_def len Stdlib_StringLib.c_string_def
      using rules.helper_chararray_full_snoc[OF nonneg, where p=dest and l="?out" and a=0]
      by (simp add: mult_1_right append_assoc)
    have frame: "DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join A F)
        (DerivedNamesSig.sepcon FunAssertion.SL.join B F)"
      if ent: "DerivedNamesSig.derivable1 A B" for A B F
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises G for z
      proof -
        obtain x y where J: "FunAssertion.SL.join x y z" and X: "x \<in> A" and Y: "y \<in> F"
          using G unfolding DerivedNamesSig.sepcon_def by auto
        have X': "x \<in> B"
          by (rule ent[unfolded DerivedNamesSig.derivable1_def, rule_format, OF X])
        show ?thesis using J X' Y unfolding DerivedNamesSig.sepcon_def by auto
      qed
      done
    show ?thesis
      unfolding idx DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="?out"])
      unfolding len DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mult_1_right mem_Collect_eq
      apply (rule conjI, rule conjI, rule content, rule refl)
      apply (rule frame[OF frame[OF merge],
        unfolded DerivedNamesSig.derivable1_def, rule_format])
      apply assumption
      done
  qed
  done

lemma proof_of_strncat_return_wit_2 [strcat_goal_vc_proofs]: "vc.strncat_return_wit_2"
  unfolding selected_size_char
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for ds ss dest src n i j
  proof -
    have idx: "j = Stdlib_StringLib.string_length ss"
      by (rule Stdlib_StringLib.c_string_zero_index_eq_length[OF h(4,9,11,1)])
    have prefix: "Positional.sublist 0 j ss = ss"
      using idx unfolding Stdlib_StringLib.string_length_def by (rule sublist_self)
    have len: "Stdlib_StringLib.string_length (ds@ss) = Stdlib_StringLib.string_length ds+j"
      unfolding Stdlib_StringLib.string_length_def using idx by (simp add: Stdlib_StringLib.string_length_def)
    have content: "Stdlib_StringLib.strncat_result ds ss n (ds@ss)"
      using h(2,5) idx unfolding Stdlib_StringLib.strncat_result_def by auto
    have nonneg: "0 <= Stdlib_StringLib.string_length ds+j"
      using Stdlib_StringLib.string_length_nonneg[of ds] h(9) by linarith
    have merge: "DerivedNamesSig.derivable1
      (DerivedNamesSig.sepcon FunAssertion.SL.join (CharArray.full dest (Stdlib_StringLib.string_length ds+j) (ds@ss))
        (store_char (dest+(Stdlib_StringLib.string_length ds+j)) 0))
      (Stdlib_StringLib.store_string CharArray.full dest (ds@ss))"
      unfolding Stdlib_StringLib.store_string_def len Stdlib_StringLib.c_string_def
      using rules.helper_chararray_full_snoc[OF nonneg, where p=dest and l="ds@ss" and a=0]
      by (simp add: mult_1_right append_assoc)
    have frame: "DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join A F)
        (DerivedNamesSig.sepcon FunAssertion.SL.join B F)"
      if ent: "DerivedNamesSig.derivable1 A B" for A B F
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises G for z
      proof -
        obtain x y where J: "FunAssertion.SL.join x y z" and X: "x \<in> A" and Y: "y \<in> F"
          using G unfolding DerivedNamesSig.sepcon_def by auto
        have X': "x \<in> B"
          by (rule ent[unfolded DerivedNamesSig.derivable1_def, rule_format, OF X])
        show ?thesis using J X' Y unfolding DerivedNamesSig.sepcon_def by auto
      qed
      done
    show ?thesis
      unfolding prefix DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (rule CollectI)
      apply (rule exI[where x="ds@ss"])
      unfolding len DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mult_1_right mem_Collect_eq
      apply (rule conjI, rule conjI, rule content, rule refl)
      apply (rule frame[OF frame[OF merge],
        unfolded DerivedNamesSig.derivable1_def, rule_format])
      apply assumption
      done
  qed
  done

end

end
