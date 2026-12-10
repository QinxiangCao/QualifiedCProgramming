theory P047_1582D_vupsen_pupsen_and_0_proof_manual
  imports P047_1582D_vupsen_pupsen_and_0_goal P047_1582D_vupsen_pupsen_and_0_proof_auto

  P047_1582D_vupsen_pupsen_and_0_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P047_1582D_vupsen_pupsen_and_0_goal.P047_1582D_vupsen_pupsen_and_0_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

(* Restore the same concrete layout operation used to parse the generated goal. *)
abbreviation sizeof_front_end_type :: "front_end_type \<Rightarrow> int" where
  "sizeof_front_end_type \<equiv> c_layout_operations_Internal.sizeof_front_end_type
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type CArch.Arch32.ptr_size"

lemma proof_of_llabs_return_wit_1_split_goal_1: "vc.llabs_return_wit_1_split_goal_1"
  by simp

lemma proof_of_llabs_return_wit_2_split_goal_1: "vc.llabs_return_wit_2_split_goal_1"
  by simp

lemma proof_of_gcdll_entail_wit_2_split_goal_1: "vc.gcdll_entail_wit_2_split_goal_1"
  unfolding  GcdValue_def
  apply (intro allI impI)
  subgoal premises H for bp ap a b
  proof -
    have A: "0 \<le> a" and B: "0 < b" using H by linarith+
    have E: "gcd b (zrem a b) = gcd a b"
      by (simp only: rem_mod__scalar_contract[OF A B] gcd_red_int[symmetric])
    show ?thesis using E H(5) by simp
  qed
  done

lemma proof_of_gcdll_entail_wit_2_split_goal_2: "vc.gcdll_entail_wit_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for bp ap a b
  proof -
    have A: "0 \<le> a" and B: "0 < b" using H by linarith+
    have "a mod b < b" using B by simp
    then show ?thesis using H(4) rem_mod__scalar_contract[OF A B] by linarith
  qed
  done

lemma proof_of_gcdll_entail_wit_2_split_goal_3: "vc.gcdll_entail_wit_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for bp ap a b
  proof -
    have A: "0 \<le> a" and B: "0 < b" using H by linarith+
    show ?thesis by (simp add: rem_mod__scalar_contract[OF A B] B)
  qed
  done

lemma proof_of_gcdll_return_wit_1_split_goal_1: "vc.gcdll_return_wit_1_split_goal_1"
  unfolding  GcdValue_def
  by (auto simp: abs_of_nonneg)

lemma proof_of_pair_fill_safety_wit_2_split_goal_1: "vc.pair_fill_safety_wit_2_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_pair_fill_safety_wit_2_split_goal_2: "vc.pair_fill_safety_wit_2_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def GcdValue_def
  by auto

lemma proof_of_pair_fill_safety_wit_4_split_goal_1: "vc.pair_fill_safety_wit_4_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto; linarith)

lemma proof_of_pair_fill_safety_wit_4_split_goal_2: "vc.pair_fill_safety_wit_4_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def GcdValue_def
  by auto

lemma proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_1: "vc.pair_fill_partial_solve_wit_3_pure_split_goal_1"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: abs_if; linarith)

lemma proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_2: "vc.pair_fill_partial_solve_wit_3_pure_split_goal_2"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: abs_if; linarith)

lemma proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_3: "vc.pair_fill_partial_solve_wit_3_pure_split_goal_3"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: abs_if; linarith)

lemma proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_4: "vc.pair_fill_partial_solve_wit_3_pure_split_goal_4"
  unfolding 
    DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto simp: abs_if; linarith)

lemma proof_of_solver_safety_wit_19_split_goal_1: "vc.solver_safety_wit_19_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs a n b s x y z
  proof -
    have h0: "-10000 \<le> Znth 0 xs 0" using H(6)[rule_format, of 0] H(2) by auto
    have h2: "-10000 \<le> Znth 2 xs 0" using H(6)[rule_format, of 2] H(2) by auto
    have "x + z \<noteq> -9223372036854775808" using h0 h2 H(7) H(9) by linarith
    then show ?thesis unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_solver_safety_wit_20_split_goal_1: "vc.solver_safety_wit_20_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs a n b s x y z
  proof -
    have h0: "Znth 0 xs 0 \<le> 10000" using H(6)[rule_format, of 0] H(2) by auto
    have h2: "Znth 2 xs 0 \<le> 10000" using H(6)[rule_format, of 2] H(2) by auto
    have "x + z \<le> 9223372036854775807" using h0 h2 H(7) H(9) by linarith
    then show ?thesis unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_solver_safety_wit_20_split_goal_2: "vc.solver_safety_wit_20_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for xs a n b s x y z
  proof -
    have h0: "-10000 \<le> Znth 0 xs 0" using H(6)[rule_format, of 0] H(2) by auto
    have h2: "-10000 \<le> Znth 2 xs 0" using H(6)[rule_format, of 2] H(2) by auto
    have "-9223372036854775808 \<le> x + z" using h0 h2 H(7) H(9) by linarith
    then show ?thesis unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_solver_entail_wit_1_split_goal_1: "vc.solver_entail_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for xs n
  proof (rule ccontr)
    assume "\<not> 3 \<le> n"
    then have "n = 2" using H(5) by linarith
    then show False using H(9) by (simp add: zrem_def)
  qed
  done

lemma legacy_solver_entail_wit_2_split_goal_1__retired:
  "(\<forall> (values::(int list)) (n_pre::int) (b_pre::int).
      (((Znth 1 values 0) <= INT64_MAX) \<longrightarrow>
      ((Znth 1 values 0) >= INT64_MIN) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 2 values 0)) ~= 0) \<longrightarrow>
      (((Znth 0 values 0) + (Znth 1 values 0)) = 0) \<longrightarrow>
      (3 <= n_pre) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      ((n_pre % 2) ~= 0) \<longrightarrow>
      ((  (Int64Array.mixed_seg b_pre (1::int) n_pre (replace_Znth ((2::int) - 1) (Some (Znth 1 values 0) :: (int option)) (repeat_Z (None :: (int option)) (n_pre - 1) :: ((int option) list)) :: ((int option) list)))
  ** (store_int64 (b_pre + (0 * sizeof(INT64))) (Znth 1 values 0))) |-- (  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by blast

lemma proof_of_solver_entail_wit_2_split_goal_spatial: "vc.solver_entail_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for xs n b
  proof -
    have count: "nat (n-1) = Suc (Suc (nat (n-3)))" using H(5) by simp
    have tail: "rules.Int64Array.mixed_seg b 3 n (replicate (nat (n-3)) None) =
      rules.Int64Array.undef_seg b 3 n"
      unfolding ArrayLib_Operations_Internal.mixed_seg_def ArrayLib_Operations_Internal.undef_seg_def
      by (rule none_tail__solver_arrays; simp)
    show ?thesis
      by (simp add: ArrayLibCore.repeat_Z_def count replace_Znth_def replace_nth_def
          ArrayLib_Operations_Internal.mixed_seg_def ArrayLib_Operations_Internal.seg_def
          ArrayLib_Operations_Internal.undef_seg_def StoreInt64AsElement_Internal.storeA_def[abs_def]
          StoreInt64AsElement_Internal.undefstoreA_def[abs_def]
          none_tail__solver_arrays
          CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
          CommonAssertion.SimpleC_Store_Operations.store_undef_array_rec.simps
          ArrayLib_Operations_Internal.mixedstoreA.simps DerivedNamesSig.derivable1_def
          DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          sep_assoc__solver_arrays sep_comm__solver_arrays
          sep_left_comm__solver_arrays sep_emp__solver_arrays emp_sep__solver_arrays)
  qed
  done

lemma proof_of_solver_entail_wit_3_4_split_goal_1: "vc.solver_entail_wit_3_4_split_goal_1"
  by (simp add:  OutputPrefix_def sublist_def zquot_def)

lemma legacy_solver_entail_wit_3_4_split_goal_2__retired:
  "(\<forall> (values::(int list)) (n_pre::int).
      ((2 <= n_pre) \<longrightarrow>
      (n_pre <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n_pre)) \<longrightarrow> ((((-10000) <= (Znth i values 0)) & ((Znth i values 0) <= 10000)) & ((Znth i values 0) ~= 0)))) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      ((n_pre % 2) = 0) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))))"
  by (auto simp only: )

(* Covered by current auto; duplicate manual and its private split retained.
lemma proof_of_solver_entail_wit_4_1_split_goal_1: "vc.solver_entail_wit_4_1_split_goal_1"
  by auto
*)

(* Covered by current auto; duplicate manual and its private split retained.
lemma proof_of_solver_entail_wit_4_2_split_goal_1: "vc.solver_entail_wit_4_2_split_goal_1"
  by auto
*)

lemma legacy_solver_entail_wit_5_1_split_goal_1__retired:
  "(\<forall> (values::(int list)) (n_pre::int) (b_pre::int) (written_2::(int list)) (i::int) (start::int).
      (((i + 1) < n_pre) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 100000) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      (\<forall> j_2::int. (((0 <= j_2) & (j_2 < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j_2 values 0)) & ((Znth j_2 values 0) <= 10000)) & ((Znth j_2 values 0) ~= 0)))) \<longrightarrow>
      (start = 0) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      ((n_pre % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written_2 ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b_pre i n_pre)) |-- (  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by blast

lemma proof_of_solver_entail_wit_5_1_split_goal_spatial: "vc.solver_entail_wit_5_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs n b ws s i
  proof -
    have bounds: "i \<le> i + 2" "i + 2 \<le> n" using h(1) by linarith+
    note split = rules.Int64Array.undef_seg_split_to_undef_seg[OF bounds, of b]
    note first = rules.Int64Array.undef_seg_to_undef_full[of b i "i+2"]
    have delta: "i + 2 - i = (2::int)" by simp
    show ?thesis
      using split first
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
      by (simp only: StoreInt64AsElement_Internal.sizeA_def delta mem_Collect_eq; blast)
  qed
  done

lemma legacy_solver_entail_wit_5_2_split_goal_1__retired:
  "(\<forall> (values::(int list)) (n_pre::int) (b_pre::int) (written_2::(int list)) (i::int) (start::int).
      (((i + 1) < n_pre) \<longrightarrow>
      (2 <= n_pre) \<longrightarrow>
      (n_pre <= 100000) \<longrightarrow>
      (n_pre = (Zlength values)) \<longrightarrow>
      (\<forall> j_2::int. (((0 <= j_2) & (j_2 < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j_2 values 0)) & ((Znth j_2 values 0) <= 10000)) & ((Znth j_2 values 0) ~= 0)))) \<longrightarrow>
      (start = 3) \<longrightarrow>
      (0 <= start) \<longrightarrow>
      (start <= i) \<longrightarrow>
      (i <= n_pre) \<longrightarrow>
      ((n_pre % 2) = (start % 2)) \<longrightarrow>
      (((i - start) % 2) = 0) \<longrightarrow>
      (OutputPrefix (sublist (0::int) i values :: (int list)) written_2 ((10000 * start) \<div> 3)) \<longrightarrow>
      ((  (Int64Array.undef_seg b_pre i n_pre)) |-- (  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n_pre)) \<longrightarrow> ((((-10000) <= (Znth j values 0)) & ((Znth j values 0) <= 10000)) & ((Znth j values 0) ~= 0))))\<rceil>\<^sub>p))))"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by blast

lemma proof_of_solver_entail_wit_5_2_split_goal_spatial: "vc.solver_entail_wit_5_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs n b ws s i
  proof -
    have bounds: "i \<le> i + 2" "i + 2 \<le> n" using h(1) by linarith+
    note split = rules.Int64Array.undef_seg_split_to_undef_seg[OF bounds, of b]
    note first = rules.Int64Array.undef_seg_to_undef_full[of b i "i+2"]
    have delta: "i + 2 - i = (2::int)" by simp
    show ?thesis
      using split first
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def
      by (simp only: StoreInt64AsElement_Internal.sizeA_def delta mem_Collect_eq; blast)
  qed
  done

lemma proof_of_llabs_return_wit_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.llabs_return_wit_1"
  apply (rule disjI2, intro allI impI)
  subgoal premises H
    using proof_of_llabs_return_wit_1_split_goal_1[ rule_format, OF H]
    by (unfold DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  done

lemma proof_of_llabs_return_wit_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.llabs_return_wit_2"
  apply (rule disjI2, intro allI impI)
  subgoal premises H
    using proof_of_llabs_return_wit_2_split_goal_1[ rule_format, OF H]
    by (unfold DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  done

lemma proof_of_gcdll_entail_wit_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.gcdll_entail_wit_2"
  apply (rule disjI2, intro allI impI)
  subgoal premises H
    using proof_of_gcdll_entail_wit_2_split_goal_1[ rule_format, OF H]
      proof_of_gcdll_entail_wit_2_split_goal_2[ rule_format, OF H]
      proof_of_gcdll_entail_wit_2_split_goal_3[ rule_format, OF H]
    by (unfold DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  done

lemma proof_of_gcdll_return_wit_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.gcdll_return_wit_1"
  apply (rule disjI2, intro allI impI)
  subgoal premises H
    using proof_of_gcdll_return_wit_1_split_goal_1[ rule_format, OF H]
    by (unfold DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def; blast)
  done

lemma proof_of_pair_fill_safety_wit_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.pair_fill_safety_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_pair_fill_safety_wit_2_split_goal_1[ rule_format, OF H]
    using proof_of_pair_fill_safety_wit_2_split_goal_2[ rule_format, OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    by auto
  done

lemma proof_of_pair_fill_safety_wit_4 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.pair_fill_safety_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_pair_fill_safety_wit_4_split_goal_1[ rule_format, OF H]
    using proof_of_pair_fill_safety_wit_4_split_goal_2[ rule_format, OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    by auto
  done

lemma proof_of_pair_fill_return_wit_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.pair_fill_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for a b out r r2 r3
  proof -
    have g: "r3 = gcd (abs a) (abs b)"
      using H(1-3) by (simp add: GcdValue_def)
    have ab: "-10000 \<le> a \<and> a \<le> 10000" using H(4,5) by auto
    have bb: "-10000 \<le> b \<and> b \<le> 10000" using H(7,8) by auto
    have pre: "OutputPrefix [a,b] [zquot b r3,zquot (-a) r3] 0"
      using pair_output_prefix__pair_fill[OF ab H(6) bb H(9)] g by simp
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="[zquot b r3,zquot (-a) r3]"])
      apply (simp only: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        mem_Collect_eq pre HOL.simp_thms)
      unfolding ArrayLib_Operations_Internal.full_def
        CommonAssertion.SimpleC_Store_Operations.store_array_def
      apply (simp add: CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
        StoreInt64AsElement_Internal.storeA_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        Collect_mem_eq HOL.simp_thms)
      apply (rule reverse_pair_emp__scalar_contract)
        apply (erule FunAssertion.SL.join_comm)
       apply (rule FunAssertion.SL.unit_join)
      apply assumption
      done
  qed
  done

lemma proof_of_pair_fill_partial_solve_wit_3_pure [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.pair_fill_partial_solve_wit_3_pure"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
    using proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_1[ rule_format, OF H]
    using proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_2[ rule_format, OF H]
    using proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_3[ rule_format, OF H]
    using proof_of_pair_fill_partial_solve_wit_3_pure_split_goal_4[ rule_format, OF H]
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    by auto
  done

lemma proof_of_solver_safety_wit_19 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_safety_wit_19"
  apply (rule disjI2)
  using proof_of_solver_safety_wit_19_split_goal_1
  by assumption

lemma proof_of_solver_safety_wit_20 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_safety_wit_20"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs a n b s x y z
  proof -
    note A = proof_of_solver_safety_wit_20_split_goal_1[ rule_format (no_asm), OF H]
    note B = proof_of_solver_safety_wit_20_split_goal_2[ rule_format (no_asm), OF H]
    show ?thesis using A B unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have bounds: "n \<le> 2147483647" "0 \<le> (2147483647::int)" "n \<ge> -2147483648" "0 \<ge> (-2147483648::int)" using H(5,6) by linarith+
    have hn: "3 \<le> n" using proof_of_solver_entail_wit_1_split_goal_1[ rule_format (no_asm), OF bounds H(5,6,7,8,9)] .
    show ?thesis using hn unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_solver_entail_wit_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n b
  proof -
    note s = proof_of_solver_entail_wit_2_split_goal_spatial[rule_format (no_asm), OF H]
    show ?thesis using s
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by simp
  qed
  done

lemma proof_of_solver_entail_wit_3_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_3_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs a n b
  proof -
    have e0: "(-10000 \<le> Znth 0 xs 0 \<and> Znth 0 xs 0 \<le> 10000) \<and> Znth 0 xs 0 \<noteq> 0"
      using H(7)[rule_format, of 0] H(2) by (auto; linarith)
    have e1: "(-10000 \<le> Znth 1 xs 0 \<and> Znth 1 xs 0 \<le> 10000) \<and> Znth 1 xs 0 \<noteq> 0"
      using H(7)[rule_format, of 1] H(2) by (auto; linarith)
    have e2: "(-10000 \<le> Znth 2 xs 0 \<and> Znth 2 xs 0 \<le> 10000) \<and> Znth 2 xs 0 \<noteq> 0"
      using H(7)[rule_format, of 2] H(2) by (auto; linarith)
    have first: "sublist 0 3 xs = [Znth 0 xs 0,Znth 1 xs 0,Znth 2 xs 0]"
      by (rule first_three__solver_arrays; use H(2,8) in linarith)
    have op: "P047_1582D_vupsen_pupsen_and_0_lib.OutputPrefix (sublist 0 3 xs)
      [Znth 2 xs 0,Znth 2 xs 0,-(Znth 0 xs 0+Znth 1 xs 0)] (zquot (10000*3) 3)"
      unfolding first
      apply (simp only: budget__solver_arrays)
      apply (rule output_prefix_three_case1__solver_initialization)
      using e0 e1 e2 H(1) by auto
    have rem: "zrem n 2 = zrem 3 2"
      by (rule odd_rem__solver_arrays; use H(2,9) in linarith)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="[Znth 2 xs 0,Znth 2 xs 0,-(Znth 0 xs 0+Znth 1 xs 0)]"])
      using H op rem
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          ArrayLib_Operations_Internal.seg_def StoreInt64AsElement_Internal.storeA_def[abs_def]
          CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
          sep_assoc__solver_arrays sep_comm__solver_arrays
          sep_left_comm__solver_arrays sep_emp__solver_arrays emp_sep__solver_arrays)
  qed
  done

lemma proof_of_solver_entail_wit_3_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_3_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs a n b start x y z
  proof -
    have e0: "(-10000 \<le> x \<and> x \<le> 10000) \<and> x \<noteq> 0"
      using H(6)[rule_format, of 0] H(2,7) by (auto; linarith)
    have e1: "(-10000 \<le> y \<and> y \<le> 10000) \<and> y \<noteq> 0"
      using H(6)[rule_format, of 1] H(2,8) by (auto; linarith)
    have e2: "(-10000 \<le> z \<and> z \<le> 10000) \<and> z \<noteq> 0"
      using H(6)[rule_format, of 2] H(2,9) by (auto; linarith)
    have first: "sublist 0 3 xs = [x,y,z]"
      using first_three__solver_arrays[of xs] H(2,4,7,8,9) by simp
    have op: "P047_1582D_vupsen_pupsen_and_0_lib.OutputPrefix (sublist 0 3 xs)
      [y,-(x+z),y] (zquot (10000*3) 3)"
      unfolding first
      apply (simp only: budget__solver_arrays)
      apply (rule output_prefix_three_case2__solver_initialization)
      using e0 e1 e2 H(10,11) by auto
    have rem: "zrem n 2 = zrem 3 2"
      by (rule odd_rem__solver_arrays; use H(2,5) in linarith)
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="[y,-(x+z),y]"])
      using H op rem
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          ArrayLib_Operations_Internal.seg_def StoreInt64AsElement_Internal.storeA_def[abs_def]
          CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
          sep_assoc__solver_arrays sep_comm__solver_arrays
          sep_left_comm__solver_arrays sep_emp__solver_arrays emp_sep__solver_arrays)
  qed
  done

lemma proof_of_solver_entail_wit_3_3 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_3_3"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs a n b
  proof -
    have e0: "(-10000 \<le> Znth 0 xs 0 \<and> Znth 0 xs 0 \<le> 10000) \<and> Znth 0 xs 0 \<noteq> 0"
      using H(8)[rule_format, of 0] H(3) by (auto; linarith)
    have e1: "(-10000 \<le> Znth 1 xs 0 \<and> Znth 1 xs 0 \<le> 10000) \<and> Znth 1 xs 0 \<noteq> 0"
      using H(8)[rule_format, of 1] H(3) by (auto; linarith)
    have e2: "(-10000 \<le> Znth 2 xs 0 \<and> Znth 2 xs 0 \<le> 10000) \<and> Znth 2 xs 0 \<noteq> 0"
      using H(8)[rule_format, of 2] H(3) by (auto; linarith)
    have first: "sublist 0 3 xs = [Znth 0 xs 0,Znth 1 xs 0,Znth 2 xs 0]"
      by (rule first_three__solver_arrays; use H(3,9) in linarith)
    have op: "P047_1582D_vupsen_pupsen_and_0_lib.OutputPrefix (sublist 0 3 xs)
      [-(Znth 1 xs 0+Znth 2 xs 0),Znth 0 xs 0,Znth 0 xs 0] (zquot (10000*3) 3)"
      unfolding first
      apply (simp only: budget__solver_arrays)
      apply (rule output_prefix_three_case3__solver_initialization)
      using e0 e1 e2 H(1,2) by auto
    have rem: "zrem n 2 = zrem 3 2"
      by (rule odd_rem__solver_arrays; use H(3,10) in linarith)
    have count: "nat n = Suc (Suc (Suc (nat (n-3))))" using H(3) by simp
    have updated: "replace_Znth (0::int) (Some (-(Znth 1 xs 0+Znth 2 xs 0)))
      (replace_Znth (2::int) (Some (Znth 0 xs 0))
        (replace_Znth (1::int) (Some (Znth 0 xs 0))
          (ArrayLibCore.repeat_Z (None::int option) n))) =
      [Some (-(Znth 1 xs 0+Znth 2 xs 0)),Some (Znth 0 xs 0),Some (Znth 0 xs 0)] @
        replicate (nat (n-3)) None"
      by (simp add: ArrayLibCore.repeat_Z_def count replace_Znth_def replace_nth_def)
    show ?thesis
      unfolding updated DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      apply (intro allI impI)
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="[-(Znth 1 xs 0+Znth 2 xs 0),Znth 0 xs 0,Znth 0 xs 0]"])
      using H op rem
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          ArrayLib_Operations_Internal.mixed_full_def CommonAssertion.SimpleC_Store_Operations.store_array_def
          ArrayLib_Operations_Internal.seg_def ArrayLib_Operations_Internal.undef_seg_def
          none_tail__solver_arrays
          CommonAssertion.SimpleC_Store_Operations.store_array_rec.simps
          ArrayLib_Operations_Internal.mixedstoreA.simps
          sep_assoc__solver_arrays sep_comm__solver_arrays
          sep_left_comm__solver_arrays sep_emp__solver_arrays emp_sep__solver_arrays)
  qed
  done

lemma proof_of_solver_entail_wit_3_4 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_3_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n
  proof -
    have P: "OutputPrefix (sublist 0 0 xs) [] (zquot (10000 * 0) 3)"
      by (rule proof_of_solver_entail_wit_3_4_split_goal_1[ rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5)])
    show ?thesis using P
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

(* Covered by current auto; duplicate manual and its private split retained.
lemma proof_of_solver_entail_wit_4_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_4_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n ws s
  proof -
    have Q: "\<forall>j::int. 0 \<le> j \<and> j < n \<longrightarrow> (-10000 \<le> Znth j xs 0 \<and> Znth j xs 0 \<le> 10000) \<and> Znth j xs 0 \<noteq> 0"
      using proof_of_solver_entail_wit_4_1_split_goal_1[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9)] by blast
    show ?thesis using Q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done
*)

(* Covered by current auto; duplicate manual and its private split retained.
lemma proof_of_solver_entail_wit_4_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_4_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for xs n ws s
  proof -
    have Q: "\<forall>j::int. 0 \<le> j \<and> j < n \<longrightarrow> (-10000 \<le> Znth j xs 0 \<and> Znth j xs 0 \<le> 10000) \<and> Znth j xs 0 \<noteq> 0"
      using proof_of_solver_entail_wit_4_2_split_goal_1[rule_format (no_asm), OF H(1) H(2) H(3) H(4) H(5) H(6) H(7) H(8) H(9)] by blast
    show ?thesis using Q
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done
*)

lemma proof_of_solver_entail_wit_5_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs n b ws s i
  proof -
    note spatial = proof_of_solver_entail_wit_5_1_split_goal_spatial[rule_format (no_asm), OF h]
    show ?thesis using spatial
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

lemma proof_of_solver_entail_wit_5_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_5_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs n b ws s i
  proof -
    note spatial = proof_of_solver_entail_wit_5_2_split_goal_spatial[rule_format (no_asm), OF h]
    show ?thesis using spatial
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by blast
  qed
  done

lemma proof_of_solver_entail_wit_6_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_6_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs a n b ws s i po
  proof -
    have ip: "0 \<le> i" using H(7,8) by linarith
    have il: "i+1 < Zlength xs" using H(4,9) by linarith
    have out: "OutputPrefix (sublist 0 (i+2) xs) (ws@po) (zquot (10000*s) 3)"
      by (rule output_prefix_append_pair__loop_extension[OF ip il H(12) H(1)])
    have rm: "zrem x 2 = x mod 2" if "0 \<le> x" for x :: int
      using that unfolding zrem_def signed_modulo_int_def
      by (auto simp: abs_of_nonneg zsgn_def split: if_splits)
    have diff: "0 \<le> i-s" using H(8) by linarith
    have diff2: "0 \<le> i+2-s" using diff by linarith
    have parity: "zrem (i+2-s) 2 = 0"
      using H(11) rm[OF diff] rm[OF diff2] by presburger
    have shifted: "Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po
       \<subseteq> Int64Array.seg b i (i+2) po"
      using Int64Array.seg_shift[of b i 0 2 po]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by (simp add: StoreInt64AsElement_Internal.sizeA_def ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def
          CommonAssertion.SimpleC_Store_Operations.store_array_def; blast)
    have merge: "DerivedNamesSig.sepcon FunAssertion.SL.join
        (Int64Array.seg b 0 i ws) (Int64Array.seg b i (i+2) po)
        \<subseteq> Int64Array.seg b 0 (i+2) (ws@po)"
      using Int64Array.seg_merge_to_seg[of 0 i "i+2" b ws po] ip
      unfolding DerivedNamesSig.derivable1_def by auto
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
      have hm: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (DerivedNamesSig.sepcon FunAssertion.SL.join
            (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po)
            (IntArray.full a n xs))
          (Int64Array.seg b 0 i ws))
        (Int64Array.undef_seg b (i+2) n)" by (rule M)
      obtain hpaw ht where jtail: "FunAssertion.SL.join hpaw ht m"
        and paw: "hpaw \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (DerivedNamesSig.sepcon FunAssertion.SL.join
            (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po)
            (IntArray.full a n xs)) (Int64Array.seg b 0 i ws)"
        and tail: "ht \<in> Int64Array.undef_seg b (i+2) n"
        using hm unfolding DerivedNamesSig.sepcon_def by blast
      obtain hpa hw where jw: "FunAssertion.SL.join hpa hw hpaw"
        and pa: "hpa \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po) (IntArray.full a n xs)"
        and pw: "hw \<in> Int64Array.seg b 0 i ws"
        using paw unfolding DerivedNamesSig.sepcon_def by blast
      obtain hp ha where ja: "FunAssertion.SL.join hp ha hpa"
        and pp: "hp \<in> Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po"
        and aa: "ha \<in> IntArray.full a n xs"
        using pa unfolding DerivedNamesSig.sepcon_def by blast
      have jac: "FunAssertion.SL.join ha hp hpa"
        by (rule FunAssertion.SL.join_comm[OF ja])
      obtain hwp where jpwh: "FunAssertion.SL.join hp hw hwp"
        and jaf: "FunAssertion.SL.join ha hwp hpaw"
        using FunAssertion.SL.join_assoc[OF jac jw] by blast
      have jwp: "FunAssertion.SL.join hw hp hwp"
        by (rule FunAssertion.SL.join_comm[OF jpwh])
      have pair: "hp \<in> Int64Array.seg b i (i+2) po" using shifted pp by auto
      have wpair: "hwp \<in> Int64Array.seg b 0 (i+2) (ws@po)"
        using merge jwp pw pair unfolding DerivedNamesSig.sepcon_def by auto
      have bound1: "s \<le> i+2" and bound2: "i+2 \<le> n" using H(8,9) by linarith+
      show ?thesis
        unfolding DerivedNamesSig.exp_def
        apply (simp only: mem_Collect_eq)
        apply (rule exI[where x="ws@po"])
        using H(2,3,4,5,6,7,10) bound1 bound2 out parity aa wpair tail jaf jtail
        unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def
        by blast
      qed
      done
  qed
  done

lemma proof_of_solver_entail_wit_6_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_entail_wit_6_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises H for xs a n b ws s i po
  proof -
    have ip: "0 \<le> i" using H(7,8) by linarith
    have il: "i+1 < Zlength xs" using H(4,9) by linarith
    have out: "OutputPrefix (sublist 0 (i+2) xs) (ws@po) (zquot (10000*s) 3)"
      by (rule output_prefix_append_pair__loop_extension[OF ip il H(12) H(1)])
    have rm: "zrem x 2 = x mod 2" if "0 \<le> x" for x :: int
      using that unfolding zrem_def signed_modulo_int_def
      by (auto simp: abs_of_nonneg zsgn_def split: if_splits)
    have diff: "0 \<le> i-s" using H(8) by linarith
    have diff2: "0 \<le> i+2-s" using diff by linarith
    have parity: "zrem (i+2-s) 2 = 0"
      using H(11) rm[OF diff] rm[OF diff2] by presburger
    have shifted: "Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po
       \<subseteq> Int64Array.seg b i (i+2) po"
      using Int64Array.seg_shift[of b i 0 2 po]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by (simp add: StoreInt64AsElement_Internal.sizeA_def ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def
          CommonAssertion.SimpleC_Store_Operations.store_array_def; blast)
    have merge: "DerivedNamesSig.sepcon FunAssertion.SL.join
        (Int64Array.seg b 0 i ws) (Int64Array.seg b i (i+2) po)
        \<subseteq> Int64Array.seg b 0 (i+2) (ws@po)"
      using Int64Array.seg_merge_to_seg[of 0 i "i+2" b ws po] ip
      unfolding DerivedNamesSig.derivable1_def by auto
    show ?thesis
      unfolding DerivedNamesSig.derivable1_def
      apply (intro allI impI)
      subgoal premises M for m
      proof -
      have hm: "m \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (DerivedNamesSig.sepcon FunAssertion.SL.join
            (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po)
            (IntArray.full a n xs))
          (Int64Array.seg b 0 i ws))
        (Int64Array.undef_seg b (i+2) n)" by (rule M)
      obtain hpaw ht where jtail: "FunAssertion.SL.join hpaw ht m"
        and paw: "hpaw \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (DerivedNamesSig.sepcon FunAssertion.SL.join
            (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po)
            (IntArray.full a n xs)) (Int64Array.seg b 0 i ws)"
        and tail: "ht \<in> Int64Array.undef_seg b (i+2) n"
        using hm unfolding DerivedNamesSig.sepcon_def by blast
      obtain hpa hw where jw: "FunAssertion.SL.join hpa hw hpaw"
        and pa: "hpa \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po) (IntArray.full a n xs)"
        and pw: "hw \<in> Int64Array.seg b 0 i ws"
        using paw unfolding DerivedNamesSig.sepcon_def by blast
      obtain hp ha where ja: "FunAssertion.SL.join hp ha hpa"
        and pp: "hp \<in> Int64Array.full (b+i*CNotation.fixed32.sizeof_front_end_type FET_int64) 2 po"
        and aa: "ha \<in> IntArray.full a n xs"
        using pa unfolding DerivedNamesSig.sepcon_def by blast
      have jac: "FunAssertion.SL.join ha hp hpa"
        by (rule FunAssertion.SL.join_comm[OF ja])
      obtain hwp where jpwh: "FunAssertion.SL.join hp hw hwp"
        and jaf: "FunAssertion.SL.join ha hwp hpaw"
        using FunAssertion.SL.join_assoc[OF jac jw] by blast
      have jwp: "FunAssertion.SL.join hw hp hwp"
        by (rule FunAssertion.SL.join_comm[OF jpwh])
      have pair: "hp \<in> Int64Array.seg b i (i+2) po" using shifted pp by auto
      have wpair: "hwp \<in> Int64Array.seg b 0 (i+2) (ws@po)"
        using merge jwp pw pair unfolding DerivedNamesSig.sepcon_def by auto
      have bound1: "s \<le> i+2" and bound2: "i+2 \<le> n" using H(8,9) by linarith+
      show ?thesis
        unfolding DerivedNamesSig.exp_def
        apply (simp only: mem_Collect_eq)
        apply (rule exI[where x="ws@po"])
        using H(2,3,4,5,6,7,10) bound1 bound2 out parity aa wpair tail jaf jtail
        unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def
        by blast
      qed
      done
  qed
  done

lemma proof_of_solver_return_wit_1 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_return_wit_1"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for xs a n b ws s i
  proof -
    have parity: "s=0 \<or> s=3" using h(6) by simp
    have result: "i=n \<and> P047_1582D_vupsen_pupsen_and_0_lib.Spec xs ws"
      by (rule output_prefix_to_spec_by_parity__final_result[OF h(1,2,3,4) parity h(8,9,10,11,12)])
    have eq: "i=n" and spec: "P047_1582D_vupsen_pupsen_and_0_lib.Spec xs ws"
      using result by auto
    show ?thesis
      unfolding eq ArrayLib_Operations_Internal.seg_def ArrayLib_Operations_Internal.full_def
        SimpleC_Store_Operations.store_array_def ArrayLib_Operations_Internal.undef_seg_def
      apply (simp only: diff_self nat_0 SimpleC_Store_Operations.store_undef_array_rec.simps)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using spec FunAssertion.SL.unit_spec
      by blast
  qed
  done

lemma proof_of_solver_return_wit_2 [P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs]: "vc.solver_return_wit_2"
  apply (rule disjI1)
  apply (intro allI impI)
  subgoal premises h for xs a n b ws s i
  proof -
    have parity: "s=0 \<or> s=3" using h(6) by simp
    have result: "i=n \<and> P047_1582D_vupsen_pupsen_and_0_lib.Spec xs ws"
      by (rule output_prefix_to_spec_by_parity__final_result[OF h(1,2,3,4) parity h(8,9,10,11,12)])
    have eq: "i=n" and spec: "P047_1582D_vupsen_pupsen_and_0_lib.Spec xs ws"
      using result by auto
    show ?thesis
      unfolding eq ArrayLib_Operations_Internal.seg_def ArrayLib_Operations_Internal.full_def
        SimpleC_Store_Operations.store_array_def ArrayLib_Operations_Internal.undef_seg_def
      apply (simp only: diff_self nat_0 SimpleC_Store_Operations.store_undef_array_rec.simps)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.sepcon_def DerivedNamesSig.emp_def
      using spec FunAssertion.SL.unit_spec
      by blast
  qed
  done

end

end
