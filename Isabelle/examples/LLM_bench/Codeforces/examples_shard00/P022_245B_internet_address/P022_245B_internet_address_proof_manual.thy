theory P022_245B_internet_address_proof_manual
  imports P022_245B_internet_address_goal P022_245B_internet_address_proof_auto "Strategy_string.string_strategy_proof"

  P022_245B_internet_address_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P022_245B_internet_address_goal.P022_245B_internet_address_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding Stdlib_StringLib.string_length_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  by (simp add:  Stdlib_StringLib.string_length_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)

lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  unfolding DerivedNamesSig.derivable1_def
    DerivedNamesSig.coq_prop_def Stdlib_StringLib.valid_string_def
    Stdlib_StringLib.all_ascii_def Stdlib_StringLib.no_inner_nul_def
  by (auto; fastforce)

lemma proof_of_solver_entail_wit_1_split_goal_spatial: "vc.solver_entail_wit_1_split_goal_spatial"
  by (simp add:
    Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
    DerivedNamesSig.derivable1_def)

lemma proof_of_solver_entail_wit_3_1_split_goal_1: "vc.solver_entail_wit_3_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain marker n p i ru k
  proof -
    have lo: "0 \<le> i + 1" using H(8,10) by linarith
    have hi: "i + 1 < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i + 1) (plain @ [0]) (0::int) = Znth (i + 1) plain 0"
      by (rule app_Znth1[OF lo hi])
    show ?thesis using H(1) read by simp
  qed
  done

lemma proof_of_solver_entail_wit_3_1_split_goal_2: "vc.solver_entail_wit_3_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for plain marker n p i ru k
  proof -
    have lo: "0 \<le> i" using H(8,10) by linarith
    have hi: "i < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i) (plain @ [0]) (0::int) = Znth (i) plain 0"
      by (rule app_Znth1[OF lo hi])
    show ?thesis using H(2) read by simp
  qed
  done

lemma proof_of_solver_entail_wit_3_2_split_goal_1: "vc.solver_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain marker n p i ru k
  proof -
    have lo: "0 \<le> i + 1" using H(8,10) by linarith
    have hi: "i + 1 < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i + 1) (plain @ [0]) (0::int) = Znth (i + 1) plain 0"
      by (rule app_Znth1[OF lo hi])
    show ?thesis using H(1) read by simp
  qed
  done

lemma proof_of_solver_entail_wit_3_2_split_goal_2: "vc.solver_entail_wit_3_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for plain marker n p i ru k
  proof -
    have lo: "0 \<le> i" using H(8,10) by linarith
    have hi: "i < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i) (plain @ [0]) (0::int) = Znth (i) plain 0"
      by (rule app_Znth1[OF lo hi])
    show ?thesis using H(2) read by simp
  qed
  done

lemma proof_of_solver_entail_wit_5_1_split_goal_spatial: "vc.solver_entail_wit_5_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for plain out n p ru k
  proof -
    have empty: "CharArray.seg out 0 0 [] = DerivedNamesSig.emp FunAssertion.SL.is_unit"
      using CharArray.seg_empty[of out 0 0]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
    have insert_unit: "\<And>m. m \<in> CharArray.undef_full out 72 \<Longrightarrow>
        \<exists>a b. FunAssertion.SL.join a b m \<and> FunAssertion.SL.is_unit a \<and>
          b \<in> CharArray.undef_seg out 0 72"
    proof -
      fix m
      assume M: "m \<in> CharArray.undef_full out 72"
      have S: "m \<in> CharArray.undef_seg out 0 72"
        using CharArray.undef_full_to_undef_seg[of out 72] M
        unfolding DerivedNamesSig.derivable1_def by (blast 6)
      obtain u where U: "FunAssertion.SL.is_unit u" "FunAssertion.SL.join m u m"
        using source_function_memory.unit_join by (blast 6)
      have J: "FunAssertion.SL.join u m m"
        by (rule source_function_memory.join_comm[OF U(2)])
      show "\<exists>a b. FunAssertion.SL.join a b m \<and> FunAssertion.SL.is_unit a \<and>
          b \<in> CharArray.undef_seg out 0 72"
        using U(1) J S by (blast 6)
    qed
    show ?thesis
      using insert_unit
      by (auto simp: H(11) Positional.sublist_def empty DerivedNamesSig.derivable1_def
          DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def)
  qed
  done

lemma proof_of_solver_entail_wit_5_2_split_goal_spatial: "vc.solver_entail_wit_5_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for plain out n p ru k
  proof -
    have empty: "CharArray.seg out 0 0 [] = DerivedNamesSig.emp FunAssertion.SL.is_unit"
      using CharArray.seg_empty[of out 0 0]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
    have insert_unit: "\<And>m. m \<in> CharArray.undef_full out 72 \<Longrightarrow>
        \<exists>a b. FunAssertion.SL.join a b m \<and> FunAssertion.SL.is_unit a \<and>
          b \<in> CharArray.undef_seg out 0 72"
    proof -
      fix m
      assume M: "m \<in> CharArray.undef_full out 72"
      have S: "m \<in> CharArray.undef_seg out 0 72"
        using CharArray.undef_full_to_undef_seg[of out 72] M
        unfolding DerivedNamesSig.derivable1_def by (blast 6)
      obtain u where U: "FunAssertion.SL.is_unit u" "FunAssertion.SL.join m u m"
        using source_function_memory.unit_join by (blast 6)
      have J: "FunAssertion.SL.join u m m"
        by (rule source_function_memory.join_comm[OF U(2)])
      show "\<exists>a b. FunAssertion.SL.join a b m \<and> FunAssertion.SL.is_unit a \<and>
          b \<in> CharArray.undef_seg out 0 72"
        using U(1) J S by (blast 6)
    qed
    show ?thesis
      using insert_unit
      by (auto simp: H(11) Positional.sublist_def empty DerivedNamesSig.derivable1_def
          DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def)
  qed
  done

lemma proof_of_solver_entail_wit_6_1_split_goal_1: "vc.solver_entail_wit_6_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain n p ru i k
    apply (rule sublist_snoc__output_copy)
    using H by linarith+
  done

lemma proof_of_solver_entail_wit_6_2_split_goal_1: "vc.solver_entail_wit_6_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain n p ru i k
    apply (rule sublist_snoc__output_copy)
    using H by linarith+
  done

lemma proof_of_solver_entail_wit_7_1_split_goal_1: "vc.solver_entail_wit_7_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain n p ru i k
  proof -
    have "i = 3" using H by linarith
    then show ?thesis by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_7_2_split_goal_1: "vc.solver_entail_wit_7_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for plain n p ru i k
  proof -
    have "i = 4" using H by linarith
    then show ?thesis by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_8_1_split_goal_1: "vc.solver_entail_wit_8_1_split_goal_1"
  by (simp add: Positional.sublist_def)

lemma proof_of_solver_entail_wit_8_2_split_goal_1: "vc.solver_entail_wit_8_2_split_goal_1"
  by (simp add: Positional.sublist_def)

lemma proof_of_solver_entail_wit_9_1_split_goal_1: "vc.solver_entail_wit_9_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n p ru i k
  proof -
    have lower: "0 <= p" using H by simp
    have bound: "i < Positional.Zlength xs" using H by linarith
    have snoc: "Positional.sublist p i xs @ [Positional.Znth i (xs @ [0]) 0] = Positional.sublist p (i+1) xs"
      by (rule sublist_snoc__output_copy[OF lower H(12) bound])
    show ?thesis using snoc H(6) by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_9_2_split_goal_1: "vc.solver_entail_wit_9_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n p ru i k
  proof -
    have lower: "0 <= p" using H by simp
    have bound: "i < Positional.Zlength xs" using H by linarith
    have snoc: "Positional.sublist p i xs @ [Positional.Znth i (xs @ [0]) 0] = Positional.sublist p (i+1) xs"
      by (rule sublist_snoc__output_copy[OF lower H(12) bound])
    show ?thesis using snoc H(6) by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_10_1_split_goal_1: "vc.solver_entail_wit_10_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n p ru i k
  proof -
    have eq: "i = ru" using H by linarith
    show ?thesis by (simp add: eq append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_10_2_split_goal_1: "vc.solver_entail_wit_10_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n p ru i k
  proof -
    have eq: "i = ru" using H by linarith
    show ?thesis by (simp add: eq append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_11_1_split_goal_1: "vc.solver_entail_wit_11_1_split_goal_1"
  by (simp add: Positional.sublist_def append_assoc)

lemma proof_of_solver_entail_wit_11_2_split_goal_1: "vc.solver_entail_wit_11_2_split_goal_1"
  by (simp add: Positional.sublist_def append_assoc)

lemma proof_of_solver_entail_wit_12_1_split_goal_1: "vc.solver_entail_wit_12_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs0 n p ru i k
  proof -
    have lo: "0 \<le> ru + 2" using H(6,8) by linarith
    have hi: "i < Zlength xs0" using H(1,2) by simp
    note step = sublist_snoc__context_copy[OF lo H(12) hi]
    show ?thesis using step by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_12_2_split_goal_1: "vc.solver_entail_wit_12_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs0 n p ru i k
  proof -
    have lo: "0 \<le> ru + 2" using H(6,8) by linarith
    have hi: "i < Zlength xs0" using H(1,2) by simp
    note step = sublist_snoc__context_copy[OF lo H(12) hi]
    show ?thesis using step by (simp add: append_assoc)
  qed
  done

lemma proof_of_solver_entail_wit_13_1_split_goal_1: "vc.solver_entail_wit_13_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    apply (rule sym, rule address_length_context__address_semantics)
    using h by linarith+
  done

lemma proof_of_solver_entail_wit_13_1_split_goal_2: "vc.solver_entail_wit_13_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for plain n p ru i k
  proof -
    have eq: "i = Zlength plain" using h by linarith
    show ?thesis
      apply (subst eq)
      by (rule address_spec_context__address_semantics; insert h; auto; linarith)
  qed
  done

lemma proof_of_solver_entail_wit_13_2_split_goal_1: "vc.solver_entail_wit_13_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    apply (rule sym, rule address_length_context__address_semantics)
    using h by linarith+
  done

lemma proof_of_solver_entail_wit_13_2_split_goal_2: "vc.solver_entail_wit_13_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for plain n p ru i k
  proof -
    have eq: "i = Zlength plain" using h by linarith
    show ?thesis
      apply (subst eq)
      by (rule address_spec_context__address_semantics; insert h; auto; linarith)
  qed
  done

lemma proof_of_solver_entail_wit_13_3_split_goal_1: "vc.solver_entail_wit_13_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    apply (rule sym, rule address_length_empty__address_semantics)
    using h by linarith+
  done

lemma proof_of_solver_entail_wit_13_3_split_goal_2: "vc.solver_entail_wit_13_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for plain n p ru k
      by (rule address_spec_empty__address_semantics; insert h; auto; linarith)
  done

lemma proof_of_solver_entail_wit_13_4_split_goal_1: "vc.solver_entail_wit_13_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    apply (rule sym, rule address_length_empty__address_semantics)
    using h by linarith+
  done

lemma proof_of_solver_entail_wit_13_4_split_goal_2: "vc.solver_entail_wit_13_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for plain n p ru k
    by (rule address_spec_empty__address_semantics; insert h; auto; linarith)
  done

lemma proof_of_solver_entail_wit_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for plain s_pre
  proof -
    note a = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), where s=s_pre, OF h]
    note b = proof_of_solver_entail_wit_1_split_goal_2[rule_format (no_asm), where s=s_pre, OF h]
    note c = proof_of_solver_entail_wit_1_split_goal_3[rule_format (no_asm), where s=s_pre, OF h]
    note d = proof_of_solver_entail_wit_1_split_goal_spatial[rule_format (no_asm), where s=s_pre, OF h]
    show ?thesis by (rule qcp_and_split[OF qcp_and_split[OF qcp_and_split[OF a b] c] d])
  qed
  done

lemma proof_of_solver_entail_wit_2_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_2_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for plain s_pre out_pre retval
  proof -
    have pp: "(4::int) = (if Znth 0 (Stdlib_StringLib.c_string plain) 0 = 104 then 4 else 3)"
      using h(1) by simp
    obtain marker where marker: "sublist 0 4 plain = [104,116,116,112]"
      "5 \<le> marker" "marker+1 < Zlength plain"
      "Znth marker plain 0 = 114" "Znth (marker+1) plain 0 = 117"
      using protocol_marker__input_scan[OF h(5) pp] by auto
    show ?thesis using h(2,3,4,5) marker
      unfolding Stdlib_StringLib.store_string_def Stdlib_StringLib.string_length_def
        Stdlib_StringLib.c_string_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_2_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_2_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for plain s_pre out_pre retval
  proof -
    have pp: "(3::int) = (if Znth 0 (Stdlib_StringLib.c_string plain) 0 = 104 then 4 else 3)"
      using h(1) by simp
    obtain marker where marker: "sublist 0 3 plain = [102,116,112]"
      "4 \<le> marker" "marker+1 < Zlength plain"
      "Znth marker plain 0 = 114" "Znth (marker+1) plain 0 = 117"
      using protocol_marker__input_scan[OF h(5) pp] by auto
    show ?thesis using h(2,3,4,5) marker
      unfolding Stdlib_StringLib.store_string_def Stdlib_StringLib.string_length_def
        Stdlib_StringLib.c_string_def DerivedNamesSig.derivable1_def
        DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_solver_entail_wit_3_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    have A: "vc.solver_entail_wit_3_1_split_goal_1"
      by (rule proof_of_solver_entail_wit_3_1_split_goal_1)
    have B: "vc.solver_entail_wit_3_1_split_goal_2"
      by (rule proof_of_solver_entail_wit_3_1_split_goal_2)
    note a = A[rule_format, OF H]
    note b = B[rule_format, OF H]
    show ?thesis using a b
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_3_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    have A: "vc.solver_entail_wit_3_2_split_goal_1"
      by (rule proof_of_solver_entail_wit_3_2_split_goal_1)
    have B: "vc.solver_entail_wit_3_2_split_goal_2"
      by (rule proof_of_solver_entail_wit_3_2_split_goal_2)
    note a = A[rule_format, OF H]
    note b = B[rule_format, OF H]
    show ?thesis using a b
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_4_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_4_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for plain s_pre out_pre marker_2 n p i ru k
  proof -
    have lo: "0 \<le> i" using H(7,9) by linarith
    have hi: "i < Zlength plain" using H(2,3) by linarith
    have read: "Znth (i) (plain @ [0]) (0::int) = Znth (i) plain 0"
      by (rule app_Znth1[OF lo hi])
    have neq: "i \<noteq> marker_2" using H(1,12) read by auto
    have advance: "i + 1 \<le> marker_2" using H(10) neq by linarith
    have lower: "p + 1 \<le> i + 1" using H(9) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=marker_2])
      using H advance lower
      by (auto simp only: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

lemma proof_of_solver_entail_wit_4_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_4_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for plain s_pre out_pre marker_2 n p i ru k
  proof -
    have lo: "0 \<le> i" using H(7,9) by linarith
    have hi: "i < Zlength plain" using H(2,3) by linarith
    have read: "Znth (i) (plain @ [0]) (0::int) = Znth (i) plain 0"
      by (rule app_Znth1[OF lo hi])
    have neq: "i \<noteq> marker_2" using H(1,12) read by auto
    have advance: "i + 1 \<le> marker_2" using H(10) neq by linarith
    have lower: "p + 1 \<le> i + 1" using H(9) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=marker_2])
      using H advance lower
      by (auto simp only: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

lemma proof_of_solver_entail_wit_4_3 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_4_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for plain s_pre out_pre marker_2 n p i ru k
  proof -
    have lo: "0 \<le> i + 1" using H(8,10) by linarith
    have hi: "i + 1 < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i + 1) (plain @ [0]) (0::int) = Znth (i + 1) plain 0"
      by (rule app_Znth1[OF lo hi])
    have neq: "i \<noteq> marker_2" using H(1,14) read by auto
    have advance: "i + 1 \<le> marker_2" using H(11) neq by linarith
    have lower: "p + 1 \<le> i + 1" using H(10) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=marker_2])
      using H advance lower
      by (auto simp only: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

lemma proof_of_solver_entail_wit_4_4 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_4_4"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for plain s_pre out_pre marker_2 n p i ru k
  proof -
    have lo: "0 \<le> i + 1" using H(8,10) by linarith
    have hi: "i + 1 < Zlength plain" using H(3,4) by linarith
    have read: "Znth (i + 1) (plain @ [0]) (0::int) = Znth (i + 1) plain 0"
      by (rule app_Znth1[OF lo hi])
    have neq: "i \<noteq> marker_2" using H(1,14) read by auto
    have advance: "i + 1 \<le> marker_2" using H(11) neq by linarith
    have lower: "p + 1 \<le> i + 1" using H(10) by linarith
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=marker_2])
      using H advance lower
      by (auto simp only: DerivedNamesSig.sepcon_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq)
  qed
  done

lemma proof_of_solver_entail_wit_5_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_5_1"
  by (rule disjI2, rule proof_of_solver_entail_wit_5_1_split_goal_spatial)

lemma proof_of_solver_entail_wit_5_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_5_2"
  by (rule disjI2, rule proof_of_solver_entail_wit_5_2_split_goal_spatial)

lemma proof_of_solver_entail_wit_6_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_6_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_6_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_6_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_6_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_6_2_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_7_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_7_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_7_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_7_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_7_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_7_2_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_8_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_8_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_8_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_8_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_8_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_8_2_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_9_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_9_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_9_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_9_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_9_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_9_2_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_10_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_10_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_10_1_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_10_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_10_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_solver_entail_wit_10_2_split_goal_1[rule_format (no_asm), OF H]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  done

lemma proof_of_solver_entail_wit_11_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_11_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note eq = proof_of_solver_entail_wit_11_1_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis
      using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_11_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_11_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note eq = proof_of_solver_entail_wit_11_2_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis
      using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_12_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_12_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note eq = proof_of_solver_entail_wit_12_1_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12) H(13) H(14)]
    show ?thesis
      using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_12_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_12_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  proof -
    note eq = proof_of_solver_entail_wit_12_2_split_goal_1[rule_format, OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12) H(13) H(14)]
    show ?thesis
      using eq
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_13_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_13_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for plain n p ru i k
  proof -
    note l = proof_of_solver_entail_wit_13_1_split_goal_1[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of i,
      THEN spec, of k]
    note s = proof_of_solver_entail_wit_13_1_split_goal_2[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of i,
      THEN spec, of k]
    have lf: "i + 5 = Zlength (Positional.sublist 0 (3::int) plain @ [58,47,47] @ Positional.sublist (3::int) ru plain @ [46,114,117] @ [47] @ Positional.sublist (ru+2) i plain)"
      using l h by (blast 6)
    have sf: "Spec plain (Positional.sublist 0 (3::int) plain @ [58,47,47] @ Positional.sublist (3::int) ru plain @ [46,114,117] @ [47] @ Positional.sublist (ru+2) i plain)"
      using s h by (blast 6)
    show ?thesis
      using lf sf by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_13_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_13_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for plain n p ru i k
  proof -
    note l = proof_of_solver_entail_wit_13_2_split_goal_1[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of i,
      THEN spec, of k]
    note s = proof_of_solver_entail_wit_13_2_split_goal_2[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of i,
      THEN spec, of k]
    have lf: "i + 5 = Zlength (Positional.sublist 0 (4::int) plain @ [58,47,47] @ Positional.sublist (4::int) ru plain @ [46,114,117] @ [47] @ Positional.sublist (ru+2) i plain)"
      using l h by (blast 6)
    have sf: "Spec plain (Positional.sublist 0 (4::int) plain @ [58,47,47] @ Positional.sublist (4::int) ru plain @ [46,114,117] @ [47] @ Positional.sublist (ru+2) i plain)"
      using s h by (blast 6)
    show ?thesis
      using lf sf by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_13_3 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_13_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for plain n p ru k
  proof -
    note l = proof_of_solver_entail_wit_13_3_split_goal_1[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of k]
    note s = proof_of_solver_entail_wit_13_3_split_goal_2[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of k]
    have lf: "ru + 6 = Zlength (Positional.sublist 0 (3::int) plain @ [58,47,47] @ Positional.sublist (3::int) ru plain @ [46,114,117])"
      using l h by (blast 6)
    have sf: "Spec plain (Positional.sublist 0 (3::int) plain @ [58,47,47] @ Positional.sublist (3::int) ru plain @ [46,114,117])"
      using s h by (blast 6)
    show ?thesis
      using lf sf by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_entail_wit_13_4 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_entail_wit_13_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for plain n p ru k
  proof -
    note l = proof_of_solver_entail_wit_13_4_split_goal_1[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of k]
    note s = proof_of_solver_entail_wit_13_4_split_goal_2[THEN spec, of plain,
      THEN spec, of n,
      THEN spec, of p,
      THEN spec, of ru,
      THEN spec, of k]
    have lf: "ru + 6 = Zlength (Positional.sublist 0 (4::int) plain @ [58,47,47] @ Positional.sublist (4::int) ru plain @ [46,114,117])"
      using l h by (blast 6)
    have sf: "Spec plain (Positional.sublist 0 (4::int) plain @ [58,47,47] @ Positional.sublist (4::int) ru plain @ [46,114,117])"
      using s h by (blast 6)
    show ?thesis
      using lf sf by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for plain0 s0 out0 address0 n0 p0 ru0 k0 m0
  proof -
    have rotated: "m0 \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join
        (CharArray.full s0 (n0+1) (plain0@[0]))
        (CharArray.seg out0 0 (k0+1) (address0@[0])))
      (CharArray.undef_seg out0 (k0+1) 72)"
      using rotate_resources__return_resources[OF H(12)] .
    show ?thesis
      unfolding DerivedNamesSig.exp_def mem_Collect_eq
      apply (rule exI[where x=address0])
      using rotated H(1) H(8) H(9)
      by (simp only: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          mem_Collect_eq ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def
          CommonAssertion.SimpleC_Store_Operations.store_array_def)
  qed
  done

lemma proof_of_solver_return_wit_2 [P022_245B_internet_address_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for plain0 s0 out0 address0 n0 p0 ru0 k0 m0
  proof -
    have rotated: "m0 \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
      (DerivedNamesSig.sepcon FunAssertion.SL.join
        (CharArray.full s0 (n0+1) (plain0@[0]))
        (CharArray.seg out0 0 (k0+1) (address0@[0])))
      (CharArray.undef_seg out0 (k0+1) 72)"
      using rotate_resources__return_resources[OF H(12)] .
    show ?thesis
      unfolding DerivedNamesSig.exp_def mem_Collect_eq
      apply (rule exI[where x=address0])
      using rotated H(1) H(8) H(9)
      by (simp only: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          mem_Collect_eq ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def
          CommonAssertion.SimpleC_Store_Operations.store_array_def)
  qed
  done

end

end

