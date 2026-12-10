theory IntArray2D_proof_manual
  imports IntArray2D_goal IntArray2D_proof_auto "Strategy_array2.array2_strategy_proof"

  IntArray2D_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: IntArray2D_goal.IntArray2D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_max_fill_array2_safety_wit_7_split_goal_1: "vc.max_fill_array2_safety_wit_7_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    have cell: "0 \<le> Znth j (Znth i rows d) 0"
      "Znth j (Znth i rows d) 0 \<le> 1"
      using H(12)[rule_format, of i j] H(14,15,2,1)
      by auto
    have bound: "s + Znth j (Znth i rows d) 0 \<le> INT_MAX"
      using cell H(16,17,1,7) by linarith
    show ?thesis
      using bound unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_7_split_goal_2: "vc.max_fill_array2_safety_wit_7_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    have cell: "0 \<le> Znth j (Znth i rows d) 0"
      "Znth j (Znth i rows d) 0 \<le> 1"
      using H(12)[rule_format, of i j] H(14,15,2,1)
      by auto
    have bound: "INT_MIN \<le> s + Znth j (Znth i rows d) 0"
      using cell H(16,17,1,7) by linarith
    show ?thesis
      using bound unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_10_split_goal_1: "vc.max_fill_array2_safety_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    have I: "i \<le> 100" using H(6,16) by linarith
    have P: "i * cols \<le> 100 * 100"
      by (rule mult_mono[OF I H(8) _ H(7)]) simp
    have B: "out + (zquot (s - 1) capacity + 1) \<le> (2147483647::int)"
      using H(2,4,8,18,20) Q P by (simp_all; linarith)
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def; linarith)
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_10_split_goal_2: "vc.max_fill_array2_safety_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    have B: "out + (zquot (s - 1) capacity + 1) \<ge> (-2147483648::int)"
      using H(2,4,8,18,19) Q by linarith
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def; linarith)
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_11_split_goal_1: "vc.max_fill_array2_safety_wit_11_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    have B: "(zquot (s - 1) capacity + 1) \<le> (2147483647::int)"
      using H(2,4,8,18,19) Q by linarith
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def; linarith)
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_11_split_goal_2: "vc.max_fill_array2_safety_wit_11_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    have B: "(zquot (s - 1) capacity + 1) \<ge> (-2147483648::int)"
      using H(2,4,8,18,19) Q by linarith
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def; linarith)
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_2_split_goal_1: "vc.max_fill_array2_entail_wit_2_split_goal_1"
  proof (intro allI impI)
  fix rows n cols capacity i out d
  assume H: "i < n" "0 \<le> i" "i \<le> n" "0 \<le> n" "n \<le> 100"
    "0 \<le> cols" "cols \<le> 100" "1 \<le> capacity" "capacity \<le> 10"
    "Zlength rows = n"
    "\<forall>r. 0 \<le> r \<and> r < n \<longrightarrow> Zlength (Znth r rows d) = cols"
    "\<forall>r c. ((0 \<le> r \<and> r < n) \<and> 0 \<le> c) \<and> c < cols \<longrightarrow>
       0 \<le> Znth c (Znth r rows d) 0 \<and> Znth c (Znth r rows d) 0 \<le> 1"
    "0 \<le> out" "out \<le> i * cols"
  have range: "0 \<le> i \<and> i < Zlength rows" using H(1,2,10) by simp
  have E: "Znth i rows [] = Znth i rows d" by (rule Znth_indep; use range in simp)
  have L: "Zlength (Znth i rows d) = cols" using H(11) H(1,2) by blast
  show "Zlength (Znth i rows []) = cols" using L E by simp
qed

lemma proof_of_max_fill_array2_entail_wit_3_split_goal_1: "vc.max_fill_array2_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    have cell: "0 \<le> Znth j (Znth i rows d) 0"
      "Znth j (Znth i rows d) 0 \<le> 1"
      using H(14)[rule_format, of i j] H(16,17,4,3)
      by auto
    have bound: "s + Znth j (Znth i rows d) 0 \<le> j + 1"
      using cell H(18,19,3,9) by linarith
    show ?thesis
      using bound unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_3_split_goal_2: "vc.max_fill_array2_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    have cell: "0 \<le> Znth j (Znth i rows d) 0"
      "Znth j (Znth i rows d) 0 \<le> 1"
      using H(14)[rule_format, of i j] H(16,17,4,3)
      by auto
    have bound: "0 \<le> s + Znth j (Znth i rows d) 0"
      using cell H(18,19,3,9) by linarith
    show ?thesis
      using bound unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by simp
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_3_split_goal_spatial: "vc.max_fill_array2_entail_wit_3_split_goal_spatial"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d h
  proof -
    have bi: "0 \<le> i" "i < n" using H(16,17) by auto
    have bj: "0 \<le> j" "j < cols" using H(4,3) by auto
    have merge_row: "DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (store_int (p + (i*cols+j)*fixed32.sizeof_front_end_type FET_int)
            (Znth j (Znth i rows d) 0))
          (IntArray.missing_i (p+i*cols*fixed32.sizeof_front_end_type FET_int) j 0 cols
            (Znth i rows d)))
        (IntArray.full (p+i*cols*fixed32.sizeof_front_end_type FET_int) cols (Znth i rows d))"
      using rules.IntArray.missing_i_merge_to_full[OF bj,
        where x="p+i*cols*fixed32.sizeof_front_end_type FET_int"
          and a="Znth j (Znth i rows d) 0" and xs="Znth i rows d"]
      by (simp add: StoreIntAsElement_Internal.storeA_def Positional.replace_Znth_Znth algebra_simps)
    have merge_matrix: "DerivedNamesSig.derivable1
        (DerivedNamesSig.sepcon FunAssertion.SL.join
          (IntArray.full (p+i*cols*fixed32.sizeof_front_end_type FET_int) cols (Znth i rows d))
          (IntArray2.missing_i p i 0 n cols rows))
        (IntArray2.full p n cols rows)"
      using rules.IntArray2.missing_i_merge_to_full[OF bi,
        where x=p and m=cols and row="Znth i rows d" and rows=rows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def StoreIntAsElement_Internal.sizeA_def
        Positional.replace_Znth_Znth)
    obtain a b ab c where
      a: "a \<in> store_int (p+(i*cols+j)*fixed32.sizeof_front_end_type FET_int)
        (Znth j (Znth i rows d) 0)"
      and b: "b \<in> IntArray.missing_i (p+i*cols*fixed32.sizeof_front_end_type FET_int)
        j 0 cols (Znth i rows d)"
      and c: "c \<in> IntArray2.missing_i p i 0 n cols rows"
      and ab: "FunAssertion.SL.join a b ab"
      and hc: "FunAssertion.SL.join ab c h"
      using H(22) unfolding DerivedNamesSig.sepcon_def by auto
    have row: "ab \<in> IntArray.full (p+i*cols*fixed32.sizeof_front_end_type FET_int)
        cols (Znth i rows d)"
      using merge_row a b ab
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
    show ?thesis using merge_matrix row c hc
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_4_1_split_goal_1: "vc.max_fill_array2_entail_wit_4_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for rows count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    show ?thesis using H(2,4,18,19,20) Q by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_4_1_split_goal_2: "vc.max_fill_array2_entail_wit_4_1_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for rows count cols capacity j i s out default
  proof -
    have Q: "1 \<le> zquot (s - 1) capacity + 1 \<and> zquot (s - 1) capacity + 1 \<le> s"
      by (rule positive_row_cost_bounds__matrix_bounds[OF H(1,9)])
    show ?thesis using H(2,4,18,19,20) Q by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_4_2_split_goal_1: "vc.max_fill_array2_entail_wit_4_2_split_goal_1"
  by (intro allI impI; simp add: algebra_simps; linarith)

lemma proof_of_max_fill_array2_safety_wit_7 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    note hi = proof_of_max_fill_array2_safety_wit_7_split_goal_1[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  rule_format]
    note lo = proof_of_max_fill_array2_safety_wit_7_split_goal_2[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  rule_format]
    show ?thesis using hi lo H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_10 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    note S1 = proof_of_max_fill_array2_safety_wit_10_split_goal_1
    note S1 = spec[OF S1, where x=rows]
    note S1 = spec[OF S1, where x=grid]
    note S1 = spec[OF S1, where x=count]
    note S1 = spec[OF S1, where x=cols]
    note S1 = spec[OF S1, where x=capacity]
    note S1 = spec[OF S1, where x=j]
    note S1 = spec[OF S1, where x=i]
    note S1 = spec[OF S1, where x=s]
    note S1 = spec[OF S1, where x=out]
    note S1 = spec[OF S1, where x=default]
    note S1 = mp[OF S1 H(1)]
    note S1 = mp[OF S1 H(2)]
    note S1 = mp[OF S1 H(3)]
    note S1 = mp[OF S1 H(4)]
    note S1 = mp[OF S1 H(5)]
    note S1 = mp[OF S1 H(6)]
    note S1 = mp[OF S1 H(7)]
    note S1 = mp[OF S1 H(8)]
    note S1 = mp[OF S1 H(9)]
    note S1 = mp[OF S1 H(10)]
    note S1 = mp[OF S1 H(11)]
    note S1 = mp[OF S1 H(12)]
    note S1 = mp[OF S1 H(13)]
    note S1 = mp[OF S1 H(14)]
    note S1 = mp[OF S1 H(15)]
    note S1 = mp[OF S1 H(16)]
    note S1 = mp[OF S1 H(17)]
    note S1 = mp[OF S1 H(18)]
    note S1 = mp[OF S1 H(19)]
    note S1 = mp[OF S1 H(20)]
    note S2 = proof_of_max_fill_array2_safety_wit_10_split_goal_2
    note S2 = spec[OF S2, where x=rows]
    note S2 = spec[OF S2, where x=grid]
    note S2 = spec[OF S2, where x=count]
    note S2 = spec[OF S2, where x=cols]
    note S2 = spec[OF S2, where x=capacity]
    note S2 = spec[OF S2, where x=j]
    note S2 = spec[OF S2, where x=i]
    note S2 = spec[OF S2, where x=s]
    note S2 = spec[OF S2, where x=out]
    note S2 = spec[OF S2, where x=default]
    note S2 = mp[OF S2 H(1)]
    note S2 = mp[OF S2 H(2)]
    note S2 = mp[OF S2 H(3)]
    note S2 = mp[OF S2 H(4)]
    note S2 = mp[OF S2 H(5)]
    note S2 = mp[OF S2 H(6)]
    note S2 = mp[OF S2 H(7)]
    note S2 = mp[OF S2 H(8)]
    note S2 = mp[OF S2 H(9)]
    note S2 = mp[OF S2 H(10)]
    note S2 = mp[OF S2 H(11)]
    note S2 = mp[OF S2 H(12)]
    note S2 = mp[OF S2 H(13)]
    note S2 = mp[OF S2 H(14)]
    note S2 = mp[OF S2 H(15)]
    note S2 = mp[OF S2 H(16)]
    note S2 = mp[OF S2 H(17)]
    note S2 = mp[OF S2 H(18)]
    note S2 = mp[OF S2 H(19)]
    note S2 = mp[OF S2 H(20)]
    show ?thesis using S1 S2
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_max_fill_array2_safety_wit_11 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_safety_wit_11"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows grid count cols capacity j i s out default
  proof -
    note S1 = proof_of_max_fill_array2_safety_wit_11_split_goal_1
    note S1 = spec[OF S1, where x=rows]
    note S1 = spec[OF S1, where x=grid]
    note S1 = spec[OF S1, where x=count]
    note S1 = spec[OF S1, where x=cols]
    note S1 = spec[OF S1, where x=capacity]
    note S1 = spec[OF S1, where x=j]
    note S1 = spec[OF S1, where x=i]
    note S1 = spec[OF S1, where x=s]
    note S1 = spec[OF S1, where x=out]
    note S1 = spec[OF S1, where x=default]
    note S1 = mp[OF S1 H(1)]
    note S1 = mp[OF S1 H(2)]
    note S1 = mp[OF S1 H(3)]
    note S1 = mp[OF S1 H(4)]
    note S1 = mp[OF S1 H(5)]
    note S1 = mp[OF S1 H(6)]
    note S1 = mp[OF S1 H(7)]
    note S1 = mp[OF S1 H(8)]
    note S1 = mp[OF S1 H(9)]
    note S1 = mp[OF S1 H(10)]
    note S1 = mp[OF S1 H(11)]
    note S1 = mp[OF S1 H(12)]
    note S1 = mp[OF S1 H(13)]
    note S1 = mp[OF S1 H(14)]
    note S1 = mp[OF S1 H(15)]
    note S1 = mp[OF S1 H(16)]
    note S1 = mp[OF S1 H(17)]
    note S1 = mp[OF S1 H(18)]
    note S1 = mp[OF S1 H(19)]
    note S1 = mp[OF S1 H(20)]
    note S2 = proof_of_max_fill_array2_safety_wit_11_split_goal_2
    note S2 = spec[OF S2, where x=rows]
    note S2 = spec[OF S2, where x=grid]
    note S2 = spec[OF S2, where x=count]
    note S2 = spec[OF S2, where x=cols]
    note S2 = spec[OF S2, where x=capacity]
    note S2 = spec[OF S2, where x=j]
    note S2 = spec[OF S2, where x=i]
    note S2 = spec[OF S2, where x=s]
    note S2 = spec[OF S2, where x=out]
    note S2 = spec[OF S2, where x=default]
    note S2 = mp[OF S2 H(1)]
    note S2 = mp[OF S2 H(2)]
    note S2 = mp[OF S2 H(3)]
    note S2 = mp[OF S2 H(4)]
    note S2 = mp[OF S2 H(5)]
    note S2 = mp[OF S2 H(6)]
    note S2 = mp[OF S2 H(7)]
    note S2 = mp[OF S2 H(8)]
    note S2 = mp[OF S2 H(9)]
    note S2 = mp[OF S2 H(10)]
    note S2 = mp[OF S2 H(11)]
    note S2 = mp[OF S2 H(12)]
    note S2 = mp[OF S2 H(13)]
    note S2 = mp[OF S2 H(14)]
    note S2 = mp[OF S2 H(15)]
    note S2 = mp[OF S2 H(16)]
    note S2 = mp[OF S2 H(17)]
    note S2 = mp[OF S2 H(18)]
    note S2 = mp[OF S2 H(19)]
    note S2 = mp[OF S2 H(20)]
    show ?thesis using S1 S2
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_2 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows n cols capacity i out d
  proof -
    note R = proof_of_max_fill_array2_entail_wit_2_split_goal_1[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=capacity], THEN spec[where x=i], THEN spec[where x=out], THEN spec[where x=d]]
    note C = legacy_max_fill_array2_entail_wit_2_split_goal_2__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=capacity], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=d]]
    note L = legacy_max_fill_array2_entail_wit_2_split_goal_3__named_migration[THEN spec[where x=rows], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=capacity], THEN spec[where x=out], THEN spec[where x=i], THEN spec[where x=d]]
    have row_length: "Zlength (Znth i rows []) = cols"
      by (rule R[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9),
        THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12),
        THEN mp, OF H(13), THEN mp, OF H(14)])
    have cells: "\<forall>r c. ((0 \<le> r \<and> r < n) \<and> 0 \<le> c) \<and> c < cols \<longrightarrow>
      0 \<le> Znth c (Znth r rows d) 0 \<and> Znth c (Znth r rows d) 0 \<le> 1"
      by (rule C[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9),
        THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12),
        THEN mp, OF H(13), THEN mp, OF H(14)])
    have lengths: "\<forall>r. 0 \<le> r \<and> r < n \<longrightarrow> Zlength (Znth r rows d) = cols"
      by (rule L[THEN mp, OF H(1), THEN mp, OF H(2), THEN mp, OF H(3),
        THEN mp, OF H(4), THEN mp, OF H(5), THEN mp, OF H(6),
        THEN mp, OF H(7), THEN mp, OF H(8), THEN mp, OF H(9),
        THEN mp, OF H(10), THEN mp, OF H(11), THEN mp, OF H(12),
        THEN mp, OF H(13), THEN mp, OF H(14)])
    show ?thesis
      using row_length cells lengths unfolding DerivedNamesSig.derivable1_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_3 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows p n cols cap j i s out d
  proof -
    note hi = proof_of_max_fill_array2_entail_wit_3_split_goal_1[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  rule_format]
    note lo = proof_of_max_fill_array2_entail_wit_3_split_goal_2[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  rule_format]
    note sp = proof_of_max_fill_array2_entail_wit_3_split_goal_spatial[THEN spec[where x=rows], THEN spec[where x=p], THEN spec[where x=n], THEN spec[where x=cols], THEN spec[where x=cap], THEN spec[where x=j], THEN spec[where x=i], THEN spec[where x=s], THEN spec[where x=out], THEN spec[where x=d],  rule_format]
    show ?thesis using hi lo sp H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by auto
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_4_1 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_entail_wit_4_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows count cols capacity j i s out default
  proof -
    note S1 = proof_of_max_fill_array2_entail_wit_4_1_split_goal_1
    note S1 = spec[OF S1, where x=rows]
    note S1 = spec[OF S1, where x=count]
    note S1 = spec[OF S1, where x=cols]
    note S1 = spec[OF S1, where x=capacity]
    note S1 = spec[OF S1, where x=j]
    note S1 = spec[OF S1, where x=i]
    note S1 = spec[OF S1, where x=s]
    note S1 = spec[OF S1, where x=out]
    note S1 = spec[OF S1, where x=default]
    note S1 = mp[OF S1 H(1)]
    note S1 = mp[OF S1 H(2)]
    note S1 = mp[OF S1 H(3)]
    note S1 = mp[OF S1 H(4)]
    note S1 = mp[OF S1 H(5)]
    note S1 = mp[OF S1 H(6)]
    note S1 = mp[OF S1 H(7)]
    note S1 = mp[OF S1 H(8)]
    note S1 = mp[OF S1 H(9)]
    note S1 = mp[OF S1 H(10)]
    note S1 = mp[OF S1 H(11)]
    note S1 = mp[OF S1 H(12)]
    note S1 = mp[OF S1 H(13)]
    note S1 = mp[OF S1 H(14)]
    note S1 = mp[OF S1 H(15)]
    note S1 = mp[OF S1 H(16)]
    note S1 = mp[OF S1 H(17)]
    note S1 = mp[OF S1 H(18)]
    note S1 = mp[OF S1 H(19)]
    note S1 = mp[OF S1 H(20)]
    note S2 = proof_of_max_fill_array2_entail_wit_4_1_split_goal_2
    note S2 = spec[OF S2, where x=rows]
    note S2 = spec[OF S2, where x=count]
    note S2 = spec[OF S2, where x=cols]
    note S2 = spec[OF S2, where x=capacity]
    note S2 = spec[OF S2, where x=j]
    note S2 = spec[OF S2, where x=i]
    note S2 = spec[OF S2, where x=s]
    note S2 = spec[OF S2, where x=out]
    note S2 = spec[OF S2, where x=default]
    note S2 = mp[OF S2 H(1)]
    note S2 = mp[OF S2 H(2)]
    note S2 = mp[OF S2 H(3)]
    note S2 = mp[OF S2 H(4)]
    note S2 = mp[OF S2 H(5)]
    note S2 = mp[OF S2 H(6)]
    note S2 = mp[OF S2 H(7)]
    note S2 = mp[OF S2 H(8)]
    note S2 = mp[OF S2 H(9)]
    note S2 = mp[OF S2 H(10)]
    note S2 = mp[OF S2 H(11)]
    note S2 = mp[OF S2 H(12)]
    note S2 = mp[OF S2 H(13)]
    note S2 = mp[OF S2 H(14)]
    note S2 = mp[OF S2 H(15)]
    note S2 = mp[OF S2 H(16)]
    note S2 = mp[OF S2 H(17)]
    note S2 = mp[OF S2 H(18)]
    note S2 = mp[OF S2 H(19)]
    note S2 = mp[OF S2 H(20)]
    note S3 = legacy_max_fill_array2_entail_wit_4_1_split_goal_3__named_migration
    note S3 = spec[OF S3, where x=rows]
    note S3 = spec[OF S3, where x=count]
    note S3 = spec[OF S3, where x=cols]
    note S3 = spec[OF S3, where x=capacity]
    note S3 = spec[OF S3, where x=out]
    note S3 = spec[OF S3, where x=s]
    note S3 = spec[OF S3, where x=i]
    note S3 = spec[OF S3, where x=j]
    note S3 = spec[OF S3, where x=default]
    note S3 = mp[OF S3 H(1)]
    note S3 = mp[OF S3 H(2)]
    note S3 = mp[OF S3 H(3)]
    note S3 = mp[OF S3 H(4)]
    note S3 = mp[OF S3 H(5)]
    note S3 = mp[OF S3 H(6)]
    note S3 = mp[OF S3 H(7)]
    note S3 = mp[OF S3 H(8)]
    note S3 = mp[OF S3 H(9)]
    note S3 = mp[OF S3 H(10)]
    note S3 = mp[OF S3 H(11)]
    note S3 = mp[OF S3 H(12)]
    note S3 = mp[OF S3 H(13)]
    note S3 = mp[OF S3 H(14)]
    note S3 = mp[OF S3 H(15)]
    note S3 = mp[OF S3 H(16)]
    note S3 = mp[OF S3 H(17)]
    note S3 = mp[OF S3 H(18)]
    note S3 = mp[OF S3 H(19)]
    note S3 = mp[OF S3 H(20)]
    note S4 = legacy_max_fill_array2_entail_wit_4_1_split_goal_4__named_migration
    note S4 = spec[OF S4, where x=rows]
    note S4 = spec[OF S4, where x=count]
    note S4 = spec[OF S4, where x=cols]
    note S4 = spec[OF S4, where x=capacity]
    note S4 = spec[OF S4, where x=out]
    note S4 = spec[OF S4, where x=s]
    note S4 = spec[OF S4, where x=i]
    note S4 = spec[OF S4, where x=j]
    note S4 = spec[OF S4, where x=default]
    note S4 = mp[OF S4 H(1)]
    note S4 = mp[OF S4 H(2)]
    note S4 = mp[OF S4 H(3)]
    note S4 = mp[OF S4 H(4)]
    note S4 = mp[OF S4 H(5)]
    note S4 = mp[OF S4 H(6)]
    note S4 = mp[OF S4 H(7)]
    note S4 = mp[OF S4 H(8)]
    note S4 = mp[OF S4 H(9)]
    note S4 = mp[OF S4 H(10)]
    note S4 = mp[OF S4 H(11)]
    note S4 = mp[OF S4 H(12)]
    note S4 = mp[OF S4 H(13)]
    note S4 = mp[OF S4 H(14)]
    note S4 = mp[OF S4 H(15)]
    note S4 = mp[OF S4 H(16)]
    note S4 = mp[OF S4 H(17)]
    note S4 = mp[OF S4 H(18)]
    note S4 = mp[OF S4 H(19)]
    note S4 = mp[OF S4 H(20)]
    show ?thesis using S1 S2 S3 S4
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_max_fill_array2_entail_wit_4_2 [IntArray2D_goal_vc_proofs]: "vc.max_fill_array2_entail_wit_4_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for rows count cols capacity j i s out default
  proof -
    note S1 = proof_of_max_fill_array2_entail_wit_4_2_split_goal_1
    note S1 = spec[OF S1, where x=rows]
    note S1 = spec[OF S1, where x=count]
    note S1 = spec[OF S1, where x=cols]
    note S1 = spec[OF S1, where x=capacity]
    note S1 = spec[OF S1, where x=j]
    note S1 = spec[OF S1, where x=i]
    note S1 = spec[OF S1, where x=s]
    note S1 = spec[OF S1, where x=out]
    note S1 = spec[OF S1, where x=default]
    note S1 = mp[OF S1 H(1)]
    note S1 = mp[OF S1 H(2)]
    note S1 = mp[OF S1 H(3)]
    note S1 = mp[OF S1 H(4)]
    note S1 = mp[OF S1 H(5)]
    note S1 = mp[OF S1 H(6)]
    note S1 = mp[OF S1 H(7)]
    note S1 = mp[OF S1 H(8)]
    note S1 = mp[OF S1 H(9)]
    note S1 = mp[OF S1 H(10)]
    note S1 = mp[OF S1 H(11)]
    note S1 = mp[OF S1 H(12)]
    note S1 = mp[OF S1 H(13)]
    note S1 = mp[OF S1 H(14)]
    note S1 = mp[OF S1 H(15)]
    note S1 = mp[OF S1 H(16)]
    note S1 = mp[OF S1 H(17)]
    note S1 = mp[OF S1 H(18)]
    note S1 = mp[OF S1 H(19)]
    note S1 = mp[OF S1 H(20)]
    note S2 = legacy_max_fill_array2_entail_wit_4_2_split_goal_2__named_migration
    note S2 = spec[OF S2, where x=rows]
    note S2 = spec[OF S2, where x=count]
    note S2 = spec[OF S2, where x=cols]
    note S2 = spec[OF S2, where x=capacity]
    note S2 = spec[OF S2, where x=out]
    note S2 = spec[OF S2, where x=s]
    note S2 = spec[OF S2, where x=i]
    note S2 = spec[OF S2, where x=j]
    note S2 = spec[OF S2, where x=default]
    note S2 = mp[OF S2 H(1)]
    note S2 = mp[OF S2 H(2)]
    note S2 = mp[OF S2 H(3)]
    note S2 = mp[OF S2 H(4)]
    note S2 = mp[OF S2 H(5)]
    note S2 = mp[OF S2 H(6)]
    note S2 = mp[OF S2 H(7)]
    note S2 = mp[OF S2 H(8)]
    note S2 = mp[OF S2 H(9)]
    note S2 = mp[OF S2 H(10)]
    note S2 = mp[OF S2 H(11)]
    note S2 = mp[OF S2 H(12)]
    note S2 = mp[OF S2 H(13)]
    note S2 = mp[OF S2 H(14)]
    note S2 = mp[OF S2 H(15)]
    note S2 = mp[OF S2 H(16)]
    note S2 = mp[OF S2 H(17)]
    note S2 = mp[OF S2 H(18)]
    note S2 = mp[OF S2 H(19)]
    note S2 = mp[OF S2 H(20)]
    note S3 = legacy_max_fill_array2_entail_wit_4_2_split_goal_3__named_migration
    note S3 = spec[OF S3, where x=rows]
    note S3 = spec[OF S3, where x=count]
    note S3 = spec[OF S3, where x=cols]
    note S3 = spec[OF S3, where x=capacity]
    note S3 = spec[OF S3, where x=out]
    note S3 = spec[OF S3, where x=s]
    note S3 = spec[OF S3, where x=i]
    note S3 = spec[OF S3, where x=j]
    note S3 = spec[OF S3, where x=default]
    note S3 = mp[OF S3 H(1)]
    note S3 = mp[OF S3 H(2)]
    note S3 = mp[OF S3 H(3)]
    note S3 = mp[OF S3 H(4)]
    note S3 = mp[OF S3 H(5)]
    note S3 = mp[OF S3 H(6)]
    note S3 = mp[OF S3 H(7)]
    note S3 = mp[OF S3 H(8)]
    note S3 = mp[OF S3 H(9)]
    note S3 = mp[OF S3 H(10)]
    note S3 = mp[OF S3 H(11)]
    note S3 = mp[OF S3 H(12)]
    note S3 = mp[OF S3 H(13)]
    note S3 = mp[OF S3 H(14)]
    note S3 = mp[OF S3 H(15)]
    note S3 = mp[OF S3 H(16)]
    note S3 = mp[OF S3 H(17)]
    note S3 = mp[OF S3 H(18)]
    note S3 = mp[OF S3 H(19)]
    note S3 = mp[OF S3 H(20)]
    show ?thesis using S1 S2 S3
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

end

end
