theory P020_1994B_fun_game_proof_manual
  imports P020_1994B_fun_game_goal P020_1994B_fun_game_proof_auto "Strategy_string.string_strategy_proof"

  P020_1994B_fun_game_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P020_1994B_fun_game_goal.P020_1994B_fun_game_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  by simp

lemma legacy_solver_entail_wit_1_split_goal_2__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (n_pre::int).
      ((n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength source))) \<longrightarrow> (((Znth i source 0) = 48) | ((Znth i source 0) = 49)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < (Zlength target))) \<longrightarrow> (((Znth i_2 target 0) = 48) | ((Znth i_2 target 0) = 49)))) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (Zlength target))) \<longrightarrow> (((Znth k_2 target 0) = 48) | ((Znth k_2 target 0) = 49))))))"
  by simp

lemma legacy_solver_entail_wit_1_split_goal_3__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (n_pre::int).
      ((n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength source))) \<longrightarrow> (((Znth i source 0) = 48) | ((Znth i source 0) = 49)))) \<longrightarrow>
      (\<forall> i_2::int. (((0 <= i_2) & (i_2 < (Zlength target))) \<longrightarrow> (((Znth i_2 target 0) = 48) | ((Znth i_2 target 0) = 49)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49))))))"
  by simp

lemma proof_of_solver_entail_wit_3_split_goal_1: "vc.solver_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises h
    using h by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq Stdlib_StringLib.string_length_def; simp only: h HOL.simp_thms)
  done

lemma proof_of_solver_entail_wit_3_split_goal_2: "vc.solver_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises h
    using h by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq Stdlib_StringLib.string_length_def; simp only: h HOL.simp_thms)
  done

lemma proof_of_solver_entail_wit_3_split_goal_3: "vc.solver_entail_wit_3_split_goal_3"
  apply (intro allI impI)
  subgoal premises h
    using binary_string_valid__game_results[OF h(9)]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq HOL.simp_thms)
  done

lemma proof_of_solver_entail_wit_3_split_goal_4: "vc.solver_entail_wit_3_split_goal_4"
  apply (intro allI impI)
  subgoal premises h
    using binary_string_valid__game_results[OF h(8)]
    by (simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def mem_Collect_eq HOL.simp_thms)
  done

lemma legacy_solver_entail_wit_3_split_goal_5__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (s_pre::int) (t_pre::int) (n_pre::int) (i::int).
      ((i = n_pre) \<longrightarrow>
      (i >= n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_4::int. (((0 <= k_4) & (k_4 < (Zlength source))) \<longrightarrow> (((Znth k_4 source 0) = 48) | ((Znth k_4 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength target))) \<longrightarrow> (((Znth k_5 target 0) = 48) | ((Znth k_5 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < i)) \<longrightarrow> ((Znth k_6 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s_pre (n_pre + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t_pre (n_pre + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(\<forall> k_3::int. (((0 <= k_3) & (k_3 < n_pre)) \<longrightarrow> ((Znth k_3 source 0) = 48)))\<rceil>\<^sub>p))))"
  apply (intro allI impI)
  subgoal premises h
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq
    apply (rule allI)
    apply (rule impI)
    by (rule h(12)[simplified h(1)])
  done

lemma legacy_solver_entail_wit_3_split_goal_6__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (s_pre::int) (t_pre::int) (n_pre::int) (i::int).
      ((i = n_pre) \<longrightarrow>
      (i >= n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_4::int. (((0 <= k_4) & (k_4 < (Zlength source))) \<longrightarrow> (((Znth k_4 source 0) = 48) | ((Znth k_4 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength target))) \<longrightarrow> (((Znth k_5 target 0) = 48) | ((Znth k_5 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < i)) \<longrightarrow> ((Znth k_6 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s_pre (n_pre + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t_pre (n_pre + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(\<forall> k_2::int. (((0 <= k_2) & (k_2 < (Zlength target))) \<longrightarrow> (((Znth k_2 target 0) = 48) | ((Znth k_2 target 0) = 49))))\<rceil>\<^sub>p))))"
  apply (intro allI impI)
  subgoal premises h
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq
    apply (rule allI)
    apply (rule impI)
    by (rule h(9))
  done

lemma legacy_solver_entail_wit_3_split_goal_7__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (s_pre::int) (t_pre::int) (n_pre::int) (i::int).
      ((i = n_pre) \<longrightarrow>
      (i >= n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_4::int. (((0 <= k_4) & (k_4 < (Zlength source))) \<longrightarrow> (((Znth k_4 source 0) = 48) | ((Znth k_4 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength target))) \<longrightarrow> (((Znth k_5 target 0) = 48) | ((Znth k_5 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < i)) \<longrightarrow> ((Znth k_6 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s_pre (n_pre + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t_pre (n_pre + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49))))\<rceil>\<^sub>p))))"
  apply (intro allI impI)
  subgoal premises h
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def mem_Collect_eq
    apply (rule allI)
    apply (rule impI)
    by (rule h(8))
  done

lemma proof_of_solver_entail_wit_3_split_goal_spatial: "vc.solver_entail_wit_3_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h
    unfolding Stdlib_StringLib.string_length_def Stdlib_StringLib.c_string_def
    apply (simp only: h(3,4)[symmetric])
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def mem_Collect_eq
    using FunAssertion.SL.join_comm by blast
  done

lemma proof_of_solver_entail_wit_4_split_goal_1: "vc.solver_entail_wit_4_split_goal_1"
  by simp

lemma legacy_solver_entail_wit_4_split_goal_2__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (n_pre::int) (i::int).
      ((i ~= n_pre) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength source))) \<longrightarrow> (((Znth k_5 source 0) = 48) | ((Znth k_5 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < (Zlength target))) \<longrightarrow> (((Znth k_6 target 0) = 48) | ((Znth k_6 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < i)) \<longrightarrow> ((Znth k_7 source 0) = 48))) \<longrightarrow>
      (\<forall> k_3::int. (((0 <= k_3) & (k_3 < i)) \<longrightarrow> ((Znth k_3 source 0) = 48)))))"
  by simp

lemma proof_of_solver_entail_wit_4_split_goal_2: "vc.solver_entail_wit_4_split_goal_2"
  apply (intro allI impI)
  subgoal premises h for source0 target0 n0 i0
  proof -
    have hi: "i0 < Zlength source0" using h(3,4) by linarith
    have read0: "Znth i0 (source0 @ [0]) 0 = Znth i0 source0 0" by (rule app_Znth1[OF h(11) hi])
    have bin0: "Znth i0 source0 0 = 48 \<or> Znth i0 source0 0 = 49"
      using h(9)[rule_format, of i0] h(11) hi by simp
    show ?thesis using bin0 h(2) read0 by auto
  qed
  done

lemma legacy_solver_entail_wit_4_split_goal_4__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (n_pre::int) (i::int).
      ((i ~= n_pre) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength source))) \<longrightarrow> (((Znth k_5 source 0) = 48) | ((Znth k_5 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < (Zlength target))) \<longrightarrow> (((Znth k_6 target 0) = 48) | ((Znth k_6 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < i)) \<longrightarrow> ((Znth k_7 source 0) = 48))) \<longrightarrow>
      (\<forall> k_2::int. (((0 <= k_2) & (k_2 < (Zlength target))) \<longrightarrow> (((Znth k_2 target 0) = 48) | ((Znth k_2 target 0) = 49))))))"
  by simp

lemma legacy_solver_entail_wit_4_split_goal_5__retired:
  "(\<forall> (target::(int list)) (source::(int list)) (n_pre::int) (i::int).
      ((i ~= n_pre) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n_pre) \<longrightarrow>
      (n_pre = (Zlength source)) \<longrightarrow>
      (n_pre = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_5::int. (((0 <= k_5) & (k_5 < (Zlength source))) \<longrightarrow> (((Znth k_5 source 0) = 48) | ((Znth k_5 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_6::int. (((0 <= k_6) & (k_6 < (Zlength target))) \<longrightarrow> (((Znth k_6 target 0) = 48) | ((Znth k_6 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      (\<forall> k_7::int. (((0 <= k_7) & (k_7 < i)) \<longrightarrow> ((Znth k_7 source 0) = 48))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49))))))"
  by simp

lemma proof_of_solver_return_wit_1_split_goal_1: "vc.solver_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for source target n i j
  proof -
    have IJ: "j = i" using H(1,14) by linarith
    have I: "0 \<le> i \<and> i < Zlength source" using H(2,9,10) by linarith
    have ZT: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k target 0 = 48"
      using H(15) IJ by simp
    have R: "rtranclp OneGameAction source target"
      by (rule game_reachable_from_first_one__game_semantics[OF I H(6) H(11) H(12) H(7) H(8) ZT])
    show ?thesis using R by (simp add: Spec_def)
  qed
  done

lemma proof_of_solver_return_wit_2_split_goal_1: "vc.solver_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for source target n i j
  proof -
    have B: "0 \<le> i \<and> i \<le> Zlength source" using H(3,10,11) by linarith
    have J: "j < Zlength target" using H(2,4,11) by linarith
    have N: "\<not> rtranclp OneGameAction source target"
    proof
      assume R: "rtranclp OneGameAction source target"
      have Z: "\<forall>k. 0 \<le> k \<and> k < i \<longrightarrow> Znth k target 0 = 48"
        using game_reachable_preserves_zero_prefix__game_semantics[OF B H(13) R] by (rule conjunct2)
      have ZJ: "Znth j target 0 = 48"
        by (rule mp[OF spec[OF Z, of j]]) (use H(14,2) in simp)
      have E: "Znth j (target @ [0]) 0 = Znth j target 0"
        by (rule app_Znth1[OF H(14) J])
      show False using H(1) E ZJ by simp
    qed
    show ?thesis using N by (simp add: Spec_def)
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_1: "vc.solver_return_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for source target s t n i ret
  proof -
    have C: "ret=0 \<longleftrightarrow> source=target"
      by (rule strncmp_equal_length_zero_iff__game_results[OF H(3,4,12,2)])
    have NR: "\<not> rtranclp P020_1994B_fun_game_lib.OneGameAction source target"
    proof
      assume R: "rtranclp P020_1994B_fun_game_lib.OneGameAction source target"
      have B: "0 \<le> n \<and> n \<le> Zlength source" using H(3,5) by linarith
      have Z: "Zlength target=Zlength source \<and>
        (\<forall>k. 0 \<le> k \<and> k<n \<longrightarrow> Znth k target 0=48)"
        by (rule P020_1994B_fun_game_lib.game_reachable_preserves_zero_prefix__game_semantics[OF B H(11) R])
      have K: "Znth k source 0=Znth k target 0" if KB: "0 \<le> k \<and> k<Zlength source" for k
      proof -
        have BN: "0 \<le> k \<and> k<n" using KB H(3) by simp
        have SX: "Znth k source 0=48" by (rule H(11)[rule_format, OF BN])
        have TX: "Znth k target 0=48" using Z[THEN conjunct2, rule_format, OF BN] .
        show ?thesis using SX TX by simp
      qed
      have "source=target" using Z K by (subst list_eq_ext[where d=0], auto)
      then show False using C H(1) by simp
    qed
    have S: "P020_1994B_fun_game_lib.Spec source target 0"
      using NR unfolding P020_1994B_fun_game_lib.Spec_def by simp
    show ?thesis unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using S by simp
  qed
  done

lemma proof_of_solver_return_wit_3_split_goal_spatial: "vc.solver_return_wit_3_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H
    using H(14,15)
    unfolding Stdlib_StringLib.c_string_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
    by (auto intro: FunAssertion.SL.join_comm)
  done

lemma proof_of_solver_return_wit_4_split_goal_1: "vc.solver_return_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for source target s t n i ret
  proof -
    have C: "ret=0 \<longleftrightarrow> source=target"
      by (rule strncmp_equal_length_zero_iff__game_results[OF H(3,4,12,2)])
    have E: "source=target" using C H(1) by simp
    have R: "rtranclp P020_1994B_fun_game_lib.OneGameAction source target" using E by simp
    have S: "P020_1994B_fun_game_lib.Spec source target 1"
      using R unfolding P020_1994B_fun_game_lib.Spec_def by simp
    show ?thesis unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      using S by simp
  qed
  done

lemma proof_of_solver_return_wit_4_split_goal_spatial: "vc.solver_return_wit_4_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H
    using H(14,15)
    unfolding Stdlib_StringLib.c_string_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
    by (auto intro: FunAssertion.SL.join_comm)
  done

lemma proof_of_solver_entail_wit_1 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n
  proof -
    note S0 = proof_of_solver_entail_wit_1_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S0
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_entail_wit_2_split_goal_1: "vc.solver_entail_wit_2_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for source target n i
  proof -
    have bound: "i < Zlength source" using H(2,3) by linarith
    have read: "Znth i (source @ [0]) 0 = Znth i source 0"
      by (rule app_Znth1[OF H(10) bound])
    have cell: "Znth i source 0 = 48" using H(1) read by simp
    show ?thesis
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k < i + 1"
      show "Znth k source 0 = 48"
      proof (cases "k < i")
        case True then show ?thesis using H(12) K by blast
      next
        case False
        have "k = i" using K False by linarith
        then show ?thesis using cell by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_entail_wit_2 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n i
  proof -
    note S0 = proof_of_solver_entail_wit_2_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S0
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_entail_wit_3 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target s t n i
  proof -
    note S0 = proof_of_solver_entail_wit_3_split_goal_1[rule_format (no_asm), OF H]
    note S1 = proof_of_solver_entail_wit_3_split_goal_2[rule_format (no_asm), OF H]
    note S2 = proof_of_solver_entail_wit_3_split_goal_3[rule_format (no_asm), OF H]
    note S3 = proof_of_solver_entail_wit_3_split_goal_4[rule_format (no_asm), OF H]
    note S4 = proof_of_solver_entail_wit_3_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using S0 S1 S2 S3 S4
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_entail_wit_4 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n i
  proof -
    note S0 = proof_of_solver_entail_wit_4_split_goal_1[rule_format (no_asm), OF H]
    note S1 = proof_of_solver_entail_wit_4_split_goal_2[rule_format (no_asm), OF H]
    show ?thesis using S0 S1
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_entail_wit_5_split_goal_1: "vc.solver_entail_wit_5_split_goal_1"
  apply (intro allI)
  apply (intro impI)
  subgoal premises H for source target n i j
  proof -
    have bound: "j < Zlength target" using H(2,4,11) by linarith
    have read: "Znth j (target @ [0]) 0 = Znth j target 0"
      by (rule app_Znth1[OF H(14) bound])
    have cell: "Znth j target 0 = 48" using H(1) read by simp
    show ?thesis
    proof (intro allI impI)
      fix k assume K: "0 \<le> k \<and> k < j + 1"
      show "Znth k target 0 = 48"
      proof (cases "k < j")
        case True then show ?thesis using H(16) K by blast
      next
        case False
        have "k = j" using K False by linarith
        then show ?thesis using cell by simp
      qed
    qed
  qed
  done

lemma proof_of_solver_entail_wit_5 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n i j
  proof -
    note S0 = proof_of_solver_entail_wit_5_split_goal_1[rule_format (no_asm), OF H]
    show ?thesis using S0
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_1 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n_pre i j
  proof -
    note S1 = proof_of_solver_return_wit_1_split_goal_1[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=j], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15)]
    show ?thesis using S1
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_2 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target n_pre i j
  proof -
    note S1 = proof_of_solver_return_wit_2_split_goal_1[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=j], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15), THEN mp, OF H(16)]
    show ?thesis using S1
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_3 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_return_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target s_pre t_pre n_pre i retval
  proof -
    note S1 = proof_of_solver_return_wit_3_split_goal_1[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=s_pre], THEN spec[where x=t_pre], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=retval], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15)]
    note S2 = proof_of_solver_return_wit_3_split_goal_spatial[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=s_pre], THEN spec[where x=t_pre], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=retval], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15)]
    show ?thesis using S1 S2
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

lemma proof_of_solver_return_wit_4 [P020_1994B_fun_game_goal_vc_proofs]: "vc.solver_return_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for source target s_pre t_pre n_pre i retval
  proof -
    note S1 = proof_of_solver_return_wit_4_split_goal_1[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=s_pre], THEN spec[where x=t_pre], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=retval], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15)]
    note S2 = proof_of_solver_return_wit_4_split_goal_spatial[THEN spec[where x=source], THEN spec[where x=target], THEN spec[where x=s_pre], THEN spec[where x=t_pre], THEN spec[where x=n_pre], THEN spec[where x=i], THEN spec[where x=retval], THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3), THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6), THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9), THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12), THEN mp, OF H(13), THEN mp, OF H(14), THEN mp, OF H(15)]
    show ?thesis using S1 S2
      by (auto simp only: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def DerivedNamesSig.truep_def mem_Collect_eq UNIV_I HOL.simp_thms)
  qed
  done

end

end
