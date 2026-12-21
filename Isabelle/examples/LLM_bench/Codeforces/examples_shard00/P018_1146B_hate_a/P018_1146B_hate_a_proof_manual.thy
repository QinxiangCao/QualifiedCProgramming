theory P018_1146B_hate_a_proof_manual
  imports P018_1146B_hate_a_goal P018_1146B_hate_a_proof_auto "Strategy_string.string_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P018_1146B_hate_a_goal.P018_1146B_hate_a_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_solver_safety_wit_12_split_goal_1: "vc.solver_safety_wit_12_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs givenp outp fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    have bound: "n - zquot k 2 \<le> 2147483647" using H(2,4,7,9) parity by linarith
    show ?thesis using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq HOL.simp_thms)
  qed
  done

lemma proof_of_solver_safety_wit_12_split_goal_2: "vc.solver_safety_wit_12_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs givenp outp fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    have bound: "-2147483648 \<le> n - zquot k 2" using H(2,4,7,9) parity by linarith
    show ?thesis using bound by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def mem_Collect_eq HOL.simp_thms)
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  unfolding  Stdlib_StringLib.string_length_def DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_solver_entail_wit_1_split_goal_2: "vc.solver_entail_wit_1_split_goal_2"
  unfolding  Stdlib_StringLib.string_length_def DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by simp

lemma proof_of_solver_entail_wit_1_split_goal_3: "vc.solver_entail_wit_1_split_goal_3"
  unfolding  DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def Stdlib_StringLib.valid_string_def Stdlib_StringLib.all_ascii_def Stdlib_StringLib.no_inner_nul_def
  by (auto; fastforce)

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_1_split_goal_4: "vc.solver_entail_wit_1_split_goal_4"
  unfolding  DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto
*)

lemma proof_of_solver_entail_wit_1_split_goal_spatial: "vc.solver_entail_wit_1_split_goal_spatial"
  unfolding  Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
  apply (intro allI impI)
  subgoal premises H for xs gp op
  proof -
    have b: "0 \<le> Zlength xs + 1" "Zlength xs + 1 \<le> 100005" using H by linarith+
    note split = rules.CharArray.undef_full_split_to_undef_seg[OF b, where x=op]
    have eq: "CharArray.undef_seg op 0 (Zlength xs+1) = CharArray.undef_full op (Zlength xs+1)"
      by (simp only: rules.CharArray.undef_full_def rules.CharArray.undef_seg_def store_undef_array_def diff_zero)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
    proof (intro allI impI)
      fix m
      assume src: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (CharArray.full gp (Zlength xs+1) (xs@[0])) (CharArray.undef_full op 100005)"
      obtain a d where ad: "FunAssertion.SL.join a d m"
        "a \<in> CharArray.full gp (Zlength xs+1) (xs@[0])"
        "d \<in> CharArray.undef_full op 100005"
        using src unfolding DerivedNamesSig.sepcon_def by auto
      obtain u v where uv: "FunAssertion.SL.join u v d"
        "u \<in> CharArray.undef_full op (Zlength xs+1)"
        "v \<in> CharArray.undef_seg op (Zlength xs+1) 100005"
        using split ad(3) unfolding DerivedNamesSig.derivable1_def eq DerivedNamesSig.sepcon_def by auto
      obtain va where va: "FunAssertion.SL.join v a va" "FunAssertion.SL.join u va m"
        using FunAssertion.SL.join_assoc[OF uv(1) FunAssertion.SL.join_comm[OF ad(1)]] by blast
      obtain au where au: "FunAssertion.SL.join a u au" "FunAssertion.SL.join v au m"
        using FunAssertion.SL.join_assoc[OF va(1) FunAssertion.SL.join_comm[OF va(2)]] by blast
      show "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (CharArray.full gp (Zlength xs+1) (xs@[0])) (CharArray.undef_full op (Zlength xs+1)))
        (CharArray.undef_seg op (Zlength xs+1) 100005)"
        using ad(2) uv(2,3) au(1) FunAssertion.SL.join_comm[OF au(2)]
        unfolding DerivedNamesSig.sepcon_def by blast
    qed
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  unfolding  DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def FilteredPrefix_def sublist_def
  by simp

lemma proof_of_solver_entail_wit_2_split_goal_2: "vc.solver_entail_wit_2_split_goal_2"
  unfolding  DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by simp

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_2_split_goal_3: "vc.solver_entail_wit_2_split_goal_3"
  unfolding  DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by auto
*)

lemma proof_of_solver_entail_wit_2_split_goal_spatial: "vc.solver_entail_wit_2_split_goal_spatial"
  unfolding  Stdlib_StringLib.c_string_def
    DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
  by (auto; blast intro: FunAssertion.SL.join_comm)

lemma proof_of_solver_entail_wit_3_1_split_goal_1: "vc.solver_entail_wit_3_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n i k
  proof -
    have r: "0 \<le> i \<and> i < Zlength given_data" using h(2,3,7) by linarith
    have rd: "Znth i (given_data @ [0]) 0 = Znth i given_data 0"
      by (rule app_Znth1) (use r in auto)
    show ?thesis using filtered_prefix_step_non_a__filter_update[OF r] h(1,12) rd by simp
  qed
  done

lemma proof_of_solver_entail_wit_3_1_split_goal_2: "vc.solver_entail_wit_3_1_split_goal_2"
  by auto

lemma proof_of_solver_entail_wit_3_2_split_goal_1: "vc.solver_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n i k
  proof -
    have r: "0 \<le> i \<and> i < Zlength given_data" using h(2,3,7) by linarith
    have rd: "Znth i (given_data @ [0]) 0 = Znth i given_data 0"
      by (rule app_Znth1) (use r in auto)
    show ?thesis using filtered_prefix_step_a__filter_update[OF r] h(1,12) rd by simp
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  unfolding  NoAInterval_def
  by auto

lemma proof_of_solver_entail_wit_4_split_goal_2: "vc.solver_entail_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    show ?thesis using H(7,9) parity by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_3: "vc.solver_entail_wit_4_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    show ?thesis using H(7,9) parity by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_4: "vc.solver_entail_wit_4_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    show ?thesis using H(7,9) parity by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_5: "vc.solver_entail_wit_4_split_goal_5"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    show ?thesis using H(7,9) parity by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_6: "vc.solver_entail_wit_4_split_goal_6"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have parity: "0 \<le> zquot k 2 \<and> k = 2 * zquot k 2 \<and> zquot k 2 \<le> k"
      by (rule nonnegative_land_one_zero_div2__parity_setup[OF H(8) H(12)])
    show ?thesis using H(7,9) parity by linarith
  qed
  done

lemma proof_of_solver_entail_wit_4_split_goal_7: "vc.solver_entail_wit_4_split_goal_7"
  apply (intro allI impI)
  subgoal premises H for xs fs n i k
  proof -
    have "i = n" using H(1,7) by linarith
    then show ?thesis using H(11) by simp
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_4_split_goal_8: "vc.solver_entail_wit_4_split_goal_8"
  by auto
*)

lemma proof_of_solver_entail_wit_5_split_goal_1: "vc.solver_entail_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n k suffix prefix i
  proof -
    have r: "0 \<le> i \<and> i < Zlength given_data" using h(2,3,14,16) by linarith
    have rd: "Znth i (given_data @ [0]) 0 = Znth i given_data 0"
      by (rule app_Znth1) (use r in auto)
    show ?thesis unfolding NoAInterval_def
    proof (intro allI impI)
      fix j assume j: "n - suffix \<le> j \<and> j < i+1"
      show "Znth j given_data 0 \<noteq> 97"
      proof (cases "j < i")
        case True
        show ?thesis using h(18) j h(13) True unfolding NoAInterval_def by auto
      next
        case False
        have "j = i" using j False by linarith
        then show ?thesis using h(1) rd by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_entail_wit_6_split_goal_1: "vc.solver_entail_wit_6_split_goal_1"
  by (simp add: MatchedSuffixPrefix_def)

lemma proof_of_solver_entail_wit_6_split_goal_2: "vc.solver_entail_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n k suffix prefix i
  proof -
    have "i=n" using h(1,16) by linarith
    then show ?thesis using h(12,17) by simp
  qed
  done

(* Retired split: no corresponding obligation in the current goal.
lemma proof_of_solver_entail_wit_6_split_goal_3: "vc.solver_entail_wit_6_split_goal_3"
  by (simp add:)
*)

lemma proof_of_solver_entail_wit_7_split_goal_1: "vc.solver_entail_wit_7_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n k suffix prefix i
  proof -
    have r: "0 \<le> prefix+i \<and> prefix+i < Zlength given_data"
      using h(2,3,13,14,17) by linarith
    have rd: "Znth (prefix+i) (given_data @ [0]) 0 = Znth (prefix+i) given_data 0"
      by (rule app_Znth1) (use r in auto)
    show ?thesis unfolding MatchedSuffixPrefix_def
    proof (intro allI impI)
      fix j assume j: "0 \<le> j \<and> j < i+1"
      show "Znth j filtered_2 0 = Znth (n-suffix+j) given_data 0"
      proof (cases "j < i")
        case True
        show ?thesis using h(19) j h(13) True unfolding MatchedSuffixPrefix_def by auto
      next
        case False
        have "j=i" using j False by linarith
        then show ?thesis using h(1,13) rd by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  proof (intro allI impI)
  fix given_data filtered n k suffix prefix i filtered_2
  assume h1: "k = Zlength filtered_2"
    and h2: "Znth i filtered 0 \<noteq> Znth (prefix+i) (given_data@[0]) 0"
    and h4: "i < suffix"
    and h5: "n = Zlength given_data" and h6: "1 \<le> Zlength given_data"
    and h7: "Zlength given_data \<le> 100000"
    and h8: "\<forall>j. 0 \<le> j \<and> j < Zlength given_data \<longrightarrow> 97 \<le> Znth j given_data 0 \<and> Znth j given_data 0 \<le> 122"
    and h9: "0 \<le> k" and h10: "k \<le> n" and h11: "k = Zlength filtered"
    and h12: "FilteredPrefix given_data n filtered" and h13: "0 \<le> suffix"
    and h14: "k = 2*suffix" and h15: "prefix = n-suffix"
    and h16: "0 \<le> prefix" and h17: "prefix \<le> n"
    and h18: "NoAInterval given_data prefix n" and h19: "0 \<le> i"
    and h20: "i \<le> suffix" and h21: "MatchedSuffixPrefix filtered given_data prefix i"
  have feq: "filtered = filter (\<lambda>c. c \<noteq> 97) given_data"
    using h5 h12 by (simp add: FilteredPrefix_def sublist_self)
  show "Spec given_data None"
    unfolding Spec_def
  proof (simp, intro allI notI)
    fix source assume gen: "GeneratesHatedAString source given_data"
    have twice: "Zlength filtered = 2*Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
      using generates_filter_twice__result_spec[OF gen] feq by simp
    have slen: "suffix = Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
      using twice h11 h14 by linarith
    have shape: "Zlength given_data = Zlength source + Zlength (filter (\<lambda>c. c \<noteq> 97) source) \<and>
      (\<forall>j. 0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) source) \<longrightarrow> Znth (Zlength source+j) given_data 0 = Znth j (filter (\<lambda>c. c \<noteq> 97) source) 0) \<and>
      (\<forall>j. 0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) source) \<longrightarrow> Znth j (filter (\<lambda>c. c \<noteq> 97) given_data) 0 = Znth j (filter (\<lambda>c. c \<noteq> 97) source) 0)"
      using generates_prefix_suffix_shape__result_spec[OF gen] by (simp add: Let_def)
    have plen: "prefix = Zlength source" using shape h5 h15 slen by linarith
    have reads: "Znth i filtered 0 = Znth (prefix+i) given_data 0"
      using conjunct2[OF shape] h4 h19 slen plen feq by auto
    have range: "0 \<le> prefix+i" "prefix+i < Zlength given_data"
      using h4 h5 h15 h16 h19 by linarith+
    have app: "Znth (prefix+i) (given_data@[0]) 0 = Znth (prefix+i) given_data 0"
      by (rule app_Znth1) (use range in auto)
    show False using reads app h2 by simp
  qed
qed

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for given_data filtered n k suffix prefix i filtered_2
  proof -
    have feq: "filtered = filter (\<lambda>c. c \<noteq> 97) given_data"
      using H(4,11) by (simp add: FilteredPrefix_def sublist_self)
    show ?thesis unfolding Spec_def
    proof (simp, intro allI notI)
      fix source assume gen: "GeneratesHatedAString source given_data"
      have twice: "Zlength filtered = 2*Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
        using generates_filter_twice__result_spec[OF gen] feq by simp
      have slen: "suffix = Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
        using twice H(10,13) by linarith
      have shape: "Zlength given_data = Zlength source + Zlength (filter (\<lambda>c. c \<noteq> 97) source) \<and>
        (\<forall>j. 0 \<le> j \<and> j < Zlength (filter (\<lambda>c. c \<noteq> 97) source) \<longrightarrow> Znth (Zlength source+j) given_data 0 = Znth j (filter (\<lambda>c. c \<noteq> 97) source) 0)"
        using generates_prefix_suffix_shape__result_spec[OF gen] by (simp add: Let_def)
      have plen: "prefix = Zlength source" using shape H(4,14) slen by linarith
      have range: "0 \<le> i-prefix \<and> i-prefix < Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
        using H(3,4,17) shape plen by linarith
      have read: "Znth i given_data 0 = Znth (i-prefix) (filter (\<lambda>c. c \<noteq> 97) source) 0"
        using conjunct2[OF shape, rule_format, OF range] plen by simp
      have non_a: "Znth (i-prefix) (filter (\<lambda>c. c \<noteq> 97) source) 0 \<noteq> 97"
        by (rule filter_contains_no_a__result_spec[OF range])
      have app: "Znth i (given_data@[0]) 0 = Znth i given_data 0"
        by (rule app_Znth1) (use H(3,4,15,17) in \<open>linarith+\<close>)
      show False using read non_a app H(2) by simp
    qed
  qed
  done

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for given_data filtered n i k filtered_2
  proof -
    have eq: "i = n" using H(2,8) by linarith
    have feq: "filtered = filter (\<lambda>c. c \<noteq> 97) given_data"
      using H(3,12) eq by (simp add: FilteredPrefix_def sublist_self)
    show ?thesis unfolding Spec_def
    proof (simp, intro allI notI)
      fix source assume gen: "GeneratesHatedAString source given_data"
      have twice: "k = 2*Zlength (filter (\<lambda>c. c \<noteq> 97) source)"
        using generates_filter_twice__result_spec[OF gen] feq H(11) by simp
      have "qcp_land k 1 = 0" using even_land_one__result_spec twice by simp
      then show False using H(13) by simp
    qed
  qed
  done

lemma proof_of_solver_safety_wit_12 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_safety_wit_12"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs givenp outp fs n i k
  proof -
    note s1 = proof_of_solver_safety_wit_12_split_goal_1[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    note s2 = proof_of_solver_safety_wit_12_split_goal_2[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9) H(10) H(11) H(12)]
    show ?thesis using s1 s2 unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by blast
  qed
  done

lemma proof_of_solver_entail_wit_1 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2
  proof -
    note S0 = proof_of_solver_entail_wit_1_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    note S1 = proof_of_solver_entail_wit_1_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    note S2 = proof_of_solver_entail_wit_1_split_goal_3[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    note S3 = proof_of_solver_entail_wit_1_split_goal_spatial[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN mp[OF _ H(1)],
      THEN mp[OF _ H(2)],
      THEN mp[OF _ H(3)]]
    show ?thesis using S0 S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3
  proof -
    note S0 = proof_of_solver_entail_wit_2_split_goal_1[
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
      THEN mp[OF _ H(7)]]
    note S1 = proof_of_solver_entail_wit_2_split_goal_2[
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
      THEN mp[OF _ H(7)]]
    note S2 = proof_of_solver_entail_wit_2_split_goal_spatial[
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
      THEN mp[OF _ H(7)]]
    show ?thesis using S0 S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_3_1 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n i k
  proof -
    note s1 = proof_of_solver_entail_wit_3_1_split_goal_1
      [rule_format (no_asm), OF h]
    note s2 = proof_of_solver_entail_wit_3_1_split_goal_2
      [rule_format (no_asm), OF h]
    show ?thesis using s1 s2
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_3_2 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n i k
  proof -
    note s1 = proof_of_solver_entail_wit_3_2_split_goal_1
      [rule_format (no_asm), OF h]
    show ?thesis using s1
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_4 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4
  proof -
    note S0 = proof_of_solver_entail_wit_4_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S1 = proof_of_solver_entail_wit_4_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S2 = proof_of_solver_entail_wit_4_split_goal_3[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S3 = proof_of_solver_entail_wit_4_split_goal_4[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S4 = proof_of_solver_entail_wit_4_split_goal_5[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S5 = proof_of_solver_entail_wit_4_split_goal_6[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    note S6 = proof_of_solver_entail_wit_4_split_goal_7[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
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
      THEN mp[OF _ H(12)]]
    show ?thesis using S0 S1 S2 S3 S4 S5 S6
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_5 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n k suffix prefix i
  proof -
    note s1 = proof_of_solver_entail_wit_5_split_goal_1
      [rule_format (no_asm), OF h]
    show ?thesis using s1
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_entail_wit_6 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for arg0 arg1 arg2 arg3 arg4 arg5 arg6
  proof -
    note S0 = proof_of_solver_entail_wit_6_split_goal_1[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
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
      THEN mp[OF _ H(15)],
      THEN mp[OF _ H(16)],
      THEN mp[OF _ H(17)]]
    note S1 = proof_of_solver_entail_wit_6_split_goal_2[
      THEN spec[where x=arg0],
      THEN spec[where x=arg1],
      THEN spec[where x=arg2],
      THEN spec[where x=arg3],
      THEN spec[where x=arg4],
      THEN spec[where x=arg5],
      THEN spec[where x=arg6],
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
      THEN mp[OF _ H(15)],
      THEN mp[OF _ H(16)],
      THEN mp[OF _ H(17)]]
    show ?thesis using S0 S1
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_7 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_entail_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for given_data filtered_2 n k suffix prefix i
  proof -
    note s1 = proof_of_solver_entail_wit_7_split_goal_1
      [rule_format (no_asm), OF h]
    show ?thesis using s1
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_solver_return_wit_1 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_return_wit_1"
  proof -
  show ?thesis
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs given0 out0 fs n k s p i fs2
  proof -
    let ?r = "sublist 0 p xs"
    let ?v = "replace_Znth p 0 (xs @ [0])"
    let ?N = "Zlength xs+1"
    let ?P = "p+1"
    let ?S = "DerivedNamesSig.sepcon FunAssertion.SL.join"
    have ieq: "i=s" using H(2,18) by linarith
    have shape: "xs = ?r @ filter (\<lambda>c. c \<noteq> 97) ?r"
      by (rule matched_result_shape__result_spec[OF H(3) _ H(11) H(13) _ H(10) H(16)])
         (use H(9,12,14,15,19) ieq in auto)
    have len: "Zlength ?r=p"
      using Zlength_sublist[of 0 p xs] H(3,14,15) by simp
    have spec: "Spec xs (Some ?r)"
      using shape unfolding Spec_def GeneratesHatedAString_def by blast
    have written: "sublist 0 ?P ?v = ?r@[0]"
      using written_prefix__result_spec[of p xs ?r] H(3,14,15) len shape by simp
    have bounds: "0 \<le> ?P" "?P \<le> ?N" "?N \<le> 100005"
      using H(3,5,14,15) by linarith+
    note split = CharArray.full_split_to_seg[OF bounds(1,2), where x=out0 and xs="?v"]
    note left = CharArray.seg_to_full[where x=out0 and lo=0 and hi="?P" and xs="sublist 0 ?P ?v"]
    note forget = CharArray.seg_to_undef_seg[where x=out0 and lo="?P" and hi="?N" and xs="sublist ?P ?N ?v"]
    note merge = CharArray.undef_seg_merge_to_undef_seg[OF bounds(2,3), where x=out0]
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
    proof (intro allI impI)
      fix mem0
      assume mem: "mem0 \<in> ?S (?S (CharArray.full out0 ?N ?v)
        (CharArray.full given0 ?N (xs@[0]))) (CharArray.undef_seg out0 ?N 100005)"
      obtain ab t where jab: "FunAssertion.SL.join ab t mem0"
        and ab: "ab \<in> ?S (CharArray.full out0 ?N ?v) (CharArray.full given0 ?N (xs@[0]))"
        and t: "t \<in> CharArray.undef_seg out0 ?N 100005"
        using mem unfolding DerivedNamesSig.sepcon_def by blast
      obtain a b where jab0: "FunAssertion.SL.join a b ab"
        and a: "a \<in> CharArray.full out0 ?N ?v"
        and b: "b \<in> CharArray.full given0 ?N (xs@[0])"
        using ab unfolding DerivedNamesSig.sepcon_def by blast
      have parts: "a \<in> ?S (CharArray.seg out0 0 ?P (sublist 0 ?P ?v))
        (CharArray.seg out0 ?P ?N (sublist ?P ?N ?v))"
        using split a unfolding DerivedNamesSig.derivable1_def by blast
      obtain pref rem where jparts: "FunAssertion.SL.join pref rem a"
        and pref: "pref \<in> CharArray.seg out0 0 ?P (sublist 0 ?P ?v)"
        and rem: "rem \<in> CharArray.seg out0 ?P ?N (sublist ?P ?N ?v)"
        using parts unfolding DerivedNamesSig.sepcon_def by blast
      have pref1: "pref \<in> CharArray.full out0 ?P (?r@[0])"
        using left pref written unfolding DerivedNamesSig.derivable1_def by simp
      have rem1: "rem \<in> CharArray.undef_seg out0 ?P ?N"
        using forget rem unfolding DerivedNamesSig.derivable1_def by blast
      obtain ar_tail where jat: "FunAssertion.SL.join a t ar_tail"
        and jbat: "FunAssertion.SL.join b ar_tail mem0"
        using FunAssertion.SL.join_assoc[OF FunAssertion.SL.join_comm[OF jab0] jab] by blast
      obtain rest where jrest: "FunAssertion.SL.join rem t rest"
        and jpref: "FunAssertion.SL.join pref rest ar_tail"
        using FunAssertion.SL.join_assoc[OF jparts jat] by blast
      have rest1: "rest \<in> CharArray.undef_seg out0 ?P 100005"
        using merge rem1 t jrest unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
      obtain pb where jpb: "FunAssertion.SL.join pref b pb"
        and jrestpb: "FunAssertion.SL.join rest pb mem0"
        using FunAssertion.SL.join_assoc[OF FunAssertion.SL.join_comm[OF jpref]
          FunAssertion.SL.join_comm[OF jbat]] by blast
      have final: "mem0 \<in> ?S (?S (CharArray.full given0 ?N (xs@[0]))
        (CharArray.full out0 ?P (?r@[0]))) (CharArray.undef_seg out0 ?P 100005)"
        using FunAssertion.SL.join_comm[OF jpb]
          FunAssertion.SL.join_comm[OF jrestpb] b pref1 rest1
        unfolding DerivedNamesSig.sepcon_def by blast
      show "mem0 \<in> DerivedNamesSig.exp (\<lambda>result.
        DerivedNamesSig.andp (DerivedNamesSig.andp (DerivedNamesSig.coq_prop ((1::int)=1))
          (DerivedNamesSig.coq_prop (Spec xs (Some result))))
          (?S (?S (CharArray.full given0 ?N (xs@[0]))
            (CharArray.full out0 (Zlength result+1) (result@[0])))
            (CharArray.undef_seg out0 (Zlength result+1) 100005)))"
        unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        using final spec len by (auto intro!: exI[where x="?r"])
    qed
  qed
  done
qed

lemma proof_of_solver_return_wit_2 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for given_data filtered n k suffix prefix i filtered_2
  proof -
    note result = proof_of_solver_return_wit_2_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_3 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for given_data filtered n k suffix prefix i filtered_2
  proof -
    note result = proof_of_solver_return_wit_3_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_return_wit_4 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for given_data filtered n i k filtered_2
  proof -
    note result = proof_of_solver_return_wit_4_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using result
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_solver_which_implies_wit_1 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_which_implies_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for xs k m
  proof -
    obtain a b where J: "FunAssertion.SL.join a b m"
      and A: "a \<in> rules.CharArray.full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k xs"
      and B: "b \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005"
      using H(1) unfolding DerivedNamesSig.sepcon_def by blast
    have L: "Zlength xs = k"
      using rules.CharArray.full_Zlength[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have N: "0 \<le> k"
      using L by (simp add: Zlength_def)
    have K: "k \<le> 100005"
      using rules.CharArray.undef_seg_valid[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=k and hi=100005] B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have U: "a \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k"
      using rules.CharArray.full_to_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs]
        rules.CharArray.seg_to_undef_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=0 and hi=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def by blast
    have S: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k)
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005)"
      unfolding DerivedNamesSig.sepcon_def using J U B by blast
    have F: "m \<in> rules.CharArray.undef_full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 100005"
      using rules.CharArray.undef_seg_merge_to_undef_full[OF N K, where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''"] S
      unfolding DerivedNamesSig.derivable1_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=xs])
      using L F by simp
  qed
  done

lemma proof_of_solver_which_implies_wit_2 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_which_implies_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for xs k m
  proof -
    obtain a b where J: "FunAssertion.SL.join a b m"
      and A: "a \<in> rules.CharArray.full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k xs"
      and B: "b \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005"
      using H(1) unfolding DerivedNamesSig.sepcon_def by blast
    have L: "Zlength xs = k"
      using rules.CharArray.full_Zlength[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have N: "0 \<le> k"
      using L by (simp add: Zlength_def)
    have K: "k \<le> 100005"
      using rules.CharArray.undef_seg_valid[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=k and hi=100005] B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have U: "a \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k"
      using rules.CharArray.full_to_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs]
        rules.CharArray.seg_to_undef_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=0 and hi=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def by blast
    have S: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k)
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005)"
      unfolding DerivedNamesSig.sepcon_def using J U B by blast
    have F: "m \<in> rules.CharArray.undef_full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 100005"
      using rules.CharArray.undef_seg_merge_to_undef_full[OF N K, where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''"] S
      unfolding DerivedNamesSig.derivable1_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=xs])
      using L F by simp
  qed
  done

lemma proof_of_solver_which_implies_wit_3 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_which_implies_wit_3"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for xs k m
  proof -
    obtain a b where J: "FunAssertion.SL.join a b m"
      and A: "a \<in> rules.CharArray.full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k xs"
      and B: "b \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005"
      using H(1) unfolding DerivedNamesSig.sepcon_def by blast
    have L: "Zlength xs = k"
      using rules.CharArray.full_Zlength[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have N: "0 \<le> k"
      using L by (simp add: Zlength_def)
    have K: "k \<le> 100005"
      using rules.CharArray.undef_seg_valid[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=k and hi=100005] B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have U: "a \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k"
      using rules.CharArray.full_to_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs]
        rules.CharArray.seg_to_undef_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=0 and hi=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def by blast
    have S: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k)
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005)"
      unfolding DerivedNamesSig.sepcon_def using J U B by blast
    have F: "m \<in> rules.CharArray.undef_full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 100005"
      using rules.CharArray.undef_seg_merge_to_undef_full[OF N K, where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''"] S
      unfolding DerivedNamesSig.derivable1_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=xs])
      using L F by simp
  qed
  done

lemma proof_of_solver_which_implies_wit_4 [P018_1146B_hate_a_goal_vc_proofs]: "vc.solver_which_implies_wit_4"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for xs k m
  proof -
    obtain a b where J: "FunAssertion.SL.join a b m"
      and A: "a \<in> rules.CharArray.full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k xs"
      and B: "b \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005"
      using H(1) unfolding DerivedNamesSig.sepcon_def by blast
    have L: "Zlength xs = k"
      using rules.CharArray.full_Zlength[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have N: "0 \<le> k"
      using L by (simp add: Zlength_def)
    have K: "k \<le> 100005"
      using rules.CharArray.undef_seg_valid[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=k and hi=100005] B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have U: "a \<in> rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k"
      using rules.CharArray.full_to_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and n=k and xs=xs]
        rules.CharArray.seg_to_undef_seg[where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''" and lo=0 and hi=k and xs=xs] A
      unfolding DerivedNamesSig.derivable1_def by blast
    have S: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 0 k)
        (rules.CharArray.undef_seg (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') k 100005)"
      unfolding DerivedNamesSig.sepcon_def using J U B by blast
    have F: "m \<in> rules.CharArray.undef_full (cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped'') 100005"
      using rules.CharArray.undef_seg_merge_to_undef_full[OF N K, where x="cenv_variable_address P018_1146B_hate_a_c_program.ProgramCEnv ''stripped''"] S
      unfolding DerivedNamesSig.derivable1_def by simp
    show ?thesis
      unfolding DerivedNamesSig.exp_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x=xs])
      using L F by simp
  qed
  done

end

end

