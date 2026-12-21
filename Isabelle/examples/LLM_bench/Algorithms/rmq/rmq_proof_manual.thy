theory rmq_proof_manual
  imports rmq_goal rmq_proof_auto

  rmq_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: rmq_goal.rmq_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>

lemma proof_of_build_safety_wit_14_split_goal_1: "vc.build_safety_wit_14_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    have B: "i + len \<le> IntLib.INT_MAX"
      using worker_Power2_plus_n_int_bound_30[OF H(4) H(7) H(2) H(11)] H(9)
      by simp
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_build_safety_wit_14_split_goal_2: "vc.build_safety_wit_14_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    have B: "IntLib.INT_MIN \<le> i + len"
      using worker_Power2_nonneg[of j] H(9,10) by linarith
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_build_safety_wit_32_split_goal_1: "vc.build_safety_wit_32_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    have B: "len * 2 \<le> IntLib.INT_MAX"
      using worker_Power2_double_int_bound_30[OF H(5) H(8)] H(10)
      by simp
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_build_safety_wit_32_split_goal_2: "vc.build_safety_wit_32_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    have B: "IntLib.INT_MIN \<le> len * 2"
      using worker_Power2_nonneg[of j] H(10) by linarith
    show ?thesis using B
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_build_entail_wit_3_split_goal_1: "vc.build_entail_wit_3_split_goal_1"
  unfolding  STBasePrefix_def by auto

lemma proof_of_build_entail_wit_4_split_goal_1: "vc.build_entail_wit_4_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n K st i
  proof -
    have K: "0 < K" using H(4) by linarith
    show "i*K < n*K" by (rule mult_strict_right_mono[OF H(1) K])
  qed
  done



lemma proof_of_build_entail_wit_6_split_goal_1: "vc.build_entail_wit_6_split_goal_1"
  by (intro allI impI; rule worker_STBasePrefix_complete_level1; assumption)

lemma proof_of_build_entail_wit_6_split_goal_2: "vc.build_entail_wit_6_split_goal_2"
  by (simp add: Power2_def Coqlib.zpow_def)

lemma proof_of_build_entail_wit_6_split_goal_3: "vc.build_entail_wit_6_split_goal_3"
  by (simp add: worker_Power2_0_1)

lemma proof_of_build_entail_wit_7_split_goal_1: "vc.build_entail_wit_7_split_goal_1"
  unfolding  rmq_lib.STLevelPrefix_def by auto

lemma proof_of_build_entail_wit_8_split_goal_1: "vc.build_entail_wit_8_split_goal_1"
  proof (intro allI impI)
  fix l n K st j half len i
  assume H: "i+len \<le> n" "1 \<le> n" "n \<le> 100000" "1 \<le> K" "K \<le> 30" "n*K \<le> 1000000" "1 \<le> j" "j < K" "half = rmq_lib.Power2 (j-1)" "len = rmq_lib.Power2 j" "0 \<le> i" "i \<le> n" "rmq_lib.STBuiltBeforeLevel l st K n j" "rmq_lib.STLevelPrefix l st K n j i"
  have P: "0 < rmq_lib.Power2 j" by (rule rmq_lib.Power2_pos; use H in linarith)
  have I: "i < n" using H P by linarith
  show "i*K+j < n*K" using row_column_bounds__build[of i n K j] H I by linarith
qed

lemma proof_of_build_entail_wit_8_split_goal_2: "vc.build_entail_wit_8_split_goal_2"
  proof (intro allI impI)
  fix l n K st j half len i
  assume H: "i+len \<le> n" "1 \<le> n" "n \<le> 100000" "1 \<le> K" "K \<le> 30" "n*K \<le> 1000000" "1 \<le> j" "j < K" "half = rmq_lib.Power2 (j-1)" "len = rmq_lib.Power2 j" "0 \<le> i" "i \<le> n" "rmq_lib.STBuiltBeforeLevel l st K n j" "rmq_lib.STLevelPrefix l st K n j i"
  have P: "0 < rmq_lib.Power2 (j-1)" by (rule rmq_lib.Power2_pos; use H in linarith)
  have D: "len = half+half" using rmq_lib.Power2_sub1_double[OF H(7)] H(9,10) by simp
  have I: "0 \<le> i+half" "i+half < n" using H P D by linarith+
  have B: "0 \<le> (i+half)*K+(j-1) \<and> (i+half)*K+(j-1) < n*K"
    by (rule row_column_bounds__build; use I H in linarith)
  show "(i+half)*K+j-1 < n*K" using B by linarith
qed

lemma proof_of_build_entail_wit_8_split_goal_3: "vc.build_entail_wit_8_split_goal_3"
  proof (intro allI impI)
  fix l n K st j half len i
  assume H: "i+len \<le> n" "1 \<le> n" "n \<le> 100000" "1 \<le> K" "K \<le> 30" "n*K \<le> 1000000" "1 \<le> j" "j < K" "half = rmq_lib.Power2 (j-1)" "len = rmq_lib.Power2 j" "0 \<le> i" "i \<le> n" "rmq_lib.STBuiltBeforeLevel l st K n j" "rmq_lib.STLevelPrefix l st K n j i"
  have P: "0 < rmq_lib.Power2 (j-1)" by (rule rmq_lib.Power2_pos; use H in linarith)
  have B: "0 \<le> (i+half)*K" by (rule mult_nonneg_nonneg; use H P in linarith)
  show "0 \<le> (i+half)*K+j-1" using B H(7) by linarith
qed

lemma proof_of_build_entail_wit_8_split_goal_4: "vc.build_entail_wit_8_split_goal_4"
  proof (intro allI impI)
  fix l n K st j half len i
  assume H: "i+len \<le> n" "1 \<le> n" "n \<le> 100000" "1 \<le> K" "K \<le> 30" "n*K \<le> 1000000" "1 \<le> j" "j < K" "half = rmq_lib.Power2 (j-1)" "len = rmq_lib.Power2 j" "0 \<le> i" "i \<le> n" "rmq_lib.STBuiltBeforeLevel l st K n j" "rmq_lib.STLevelPrefix l st K n j i"
  have P: "0 < rmq_lib.Power2 j" by (rule rmq_lib.Power2_pos; use H in linarith)
  have I: "i < n" using H P by linarith
  have B: "0 \<le> i*K+(j-1) \<and> i*K+(j-1) < n*K"
    by (rule row_column_bounds__build; use I H in linarith)
  show "i*K+j-1 < n*K" using B by linarith
qed







lemma proof_of_build_entail_wit_9_2_split_goal_1: "vc.build_entail_wit_9_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    have C: "Znth (i*K+j-1) st 0 < Znth ((i+half)*K+j-1) st 0" using H(1) by simp
    show ?thesis
      by (rule right_level_step__build[OF H(7,8,9,10,11,12) refl refl C H(19,20)])
  qed
  done

lemma proof_of_build_entail_wit_9_2_split_goal_2: "vc.build_entail_wit_9_2_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
    by (rule lower_levels_update__build[OF H(19,11,7,8)])
  done

lemma proof_of_build_entail_wit_9_2_split_goal_3: "vc.build_entail_wit_9_2_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    have P: "0 < Power2 j" by (rule Power2_pos; use H(7) in linarith)
    show ?thesis using P H(10,12) by linarith
  qed
  done

lemma proof_of_build_entail_wit_10_split_goal_1: "vc.build_entail_wit_10_split_goal_1"
  by (intro allI impI; rule rmq_lib.STLevelPrefix_exit_to_built_step; assumption)

lemma proof_of_build_entail_wit_10_split_goal_2: "vc.build_entail_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    have P: "0 \<le> j" using H by linarith
    show ?thesis using rmq_lib.Power2_step[OF P] H(10) by simp
  qed
  done

lemma proof_of_build_entail_wit_10_split_goal_3: "vc.build_entail_wit_10_split_goal_3"
  by simp

lemma proof_of_build_return_wit_1_split_goal_1: "vc.build_return_wit_1_split_goal_1"
  unfolding  rmq_lib.STBuilt_def
  apply (intro allI impI)
  subgoal premises H for l n K st j half len
  proof -
    have J: "j = K" using H by linarith
    show ?thesis using H(11) J by simp
  qed
  done

lemma proof_of_query_entail_wit_1_split_goal_1: "vc.query_entail_wit_1_split_goal_1"
  by (simp add: rmq_lib.worker_Power2_0_1)

lemma proof_of_query_entail_wit_2_split_goal_1: "vc.query_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H using rmq_lib.Power2_step[OF H(11)] H(13) by simp
  done

lemma proof_of_query_entail_wit_2_split_goal_2: "vc.query_entail_wit_2_split_goal_2"
  proof (intro allI impI)
  fix l :: "int list" and st_l :: "int list" and n :: int and K :: int and left :: int and right :: int and len :: int and k :: int and pow :: int
  assume H: "pow*2 \<le> len" "n \<le> 100000" "1 \<le> K" "K \<le> 30"
    "n*K \<le> 1000000" "n < rmq_lib.Power2 K" "0 \<le> left" "left \<le> right"
    "right < n" "len = right-left+1" "0 \<le> k" "k < K" "pow = rmq_lib.Power2 k"
    "1 \<le> pow" "pow \<le> len" "rmq_lib.STBuilt l st_l K n"
  have B: "1 \<le> len \<and> len \<le> n \<and> 1 \<le> K \<and> n < rmq_lib.Power2 K \<and> 0 \<le> k \<and> k < K \<and> 1 \<le> pow"
    using H by linarith
  have S: "0 \<le> k \<and> pow = rmq_lib.Power2 k \<and> rmq_lib.Power2 k \<le> len" using H by simp
  show "k+1 < K" using rmq_lib.QueryLogBounds_step[OF H(1) B S] by (blast 6)
qed

lemma proof_of_query_entail_wit_3_split_goal_1: "vc.query_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l st_l n K left right len k pow
  proof -
    have R: "0 \<le> right-pow+1" "right-pow+1 < n" using H by linarith+
    have P: "0 < K" using H by linarith
    show ?thesis using row_column_bounds__query[OF R P H(11,12)] by (blast 6)
  qed
  done

lemma proof_of_query_entail_wit_3_split_goal_2: "vc.query_entail_wit_3_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for l st_l n K left right len k pow
  proof -
    have R: "0 \<le> right-pow+1" "right-pow+1 < n" using H by linarith+
    have P: "0 < K" using H by linarith
    show ?thesis using row_column_bounds__query[OF R P H(11,12)] by (blast 6)
  qed
  done

lemma proof_of_query_entail_wit_3_split_goal_3: "vc.query_entail_wit_3_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for l st_l n K left right len k pow
  proof -
    have R: "left < n" using H by linarith
    have P: "0 < K" using H by linarith
    show ?thesis using row_column_bounds__query[OF H(7) R P H(11,12)] by (blast 6)
  qed
  done

lemma proof_of_query_return_wit_1_split_goal_1: "vc.query_return_wit_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l st n K left right len k pow
  proof -
    have LOG: "(0 \<le> k \<and> pow = Power2 k \<and> Power2 k \<le> len) \<and> len < Power2 (k+1)"
      using H(11,13,15,16) Power2_step[OF H(11)] by auto
    have BUILT: "\<forall>i j. 0 \<le> i \<and> 0 \<le> j \<and> j < K \<and> i + Power2 j \<le> n \<longrightarrow> STCellRangeMax l st K i j"
      using H(21) unfolding STBuilt_def STBuiltBeforeLevel_def .
    have LP: "0 \<le> left \<and> 0 \<le> k \<and> k < K \<and> left + Power2 k \<le> n"
      using H(7-15) by linarith
    have RP: "0 \<le> right-pow+1 \<and> 0 \<le> k \<and> k < K \<and> right-pow+1 + Power2 k \<le> n"
      using H(7-15) by linarith
    have L: "STCellRangeMax l st K left k" by (rule BUILT[rule_format, OF LP])
    have R: "STCellRangeMax l st K (right-pow+1) k" by (rule BUILT[rule_format, OF RP])
    have RESULT: "\<forall>dummy::int. RangeMaxValue l left (right+1) (Znth ((right-pow+1)*K+k) st 0)"
      by (rule RangeMaxValue_sparse_query_right[OF H(10) refl refl LOG L R H(1)])
    show ?thesis using RESULT by simp
  qed
  done

lemma proof_of_query_return_wit_2_split_goal_1: "vc.query_return_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for l st n K left right len k pow
  proof -
    have LOG: "(0 \<le> k \<and> pow = Power2 k \<and> Power2 k \<le> len) \<and> len < Power2 (k+1)"
      using H(11,13,15,16) Power2_step[OF H(11)] by auto
    have BUILT: "\<forall>i j. 0 \<le> i \<and> 0 \<le> j \<and> j < K \<and> i + Power2 j \<le> n \<longrightarrow> STCellRangeMax l st K i j"
      using H(21) unfolding STBuilt_def STBuiltBeforeLevel_def .
    have LP: "0 \<le> left \<and> 0 \<le> k \<and> k < K \<and> left + Power2 k \<le> n"
      using H(7-15) by linarith
    have RP: "0 \<le> right-pow+1 \<and> 0 \<le> k \<and> k < K \<and> right-pow+1 + Power2 k \<le> n"
      using H(7-15) by linarith
    have L: "STCellRangeMax l st K left k" by (rule BUILT[rule_format, OF LP])
    have R: "STCellRangeMax l st K (right-pow+1) k" by (rule BUILT[rule_format, OF RP])
    have RESULT: "\<forall>dummy::int. RangeMaxValue l left (right+1) (Znth (left*K+k) st 0)"
      by (rule RangeMaxValue_sparse_query_left[OF H(10) refl refl LOG L R H(1)])
    show ?thesis using RESULT by simp
  qed
  done

lemma proof_of_build_safety_wit_14 [rmq_goal_vc_proofs]: "vc.build_safety_wit_14"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    note U = proof_of_build_safety_wit_14_split_goal_1[ rule_format, OF H]
    note L = proof_of_build_safety_wit_14_split_goal_2[ rule_format, OF H]
    show ?thesis using U L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

lemma proof_of_build_safety_wit_32 [rmq_goal_vc_proofs]: "vc.build_safety_wit_32"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l arr n K st sl j half len i
  proof -
    note U = proof_of_build_safety_wit_32_split_goal_1[ rule_format, OF H]
    note L = proof_of_build_safety_wit_32_split_goal_2[ rule_format, OF H]
    show ?thesis using U L
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by (blast 6)
  qed
  done

lemma proof_of_build_entail_wit_3 [rmq_goal_vc_proofs]: "vc.build_entail_wit_3"
  apply (rule disjI2)
  using proof_of_build_entail_wit_3_split_goal_1
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by simp

lemma proof_of_build_entail_wit_4 [rmq_goal_vc_proofs]: "vc.build_entail_wit_4"
  apply (rule disjI2)
  using proof_of_build_entail_wit_4_split_goal_1
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by simp

lemma proof_of_build_entail_wit_5 [rmq_goal_vc_proofs]: "vc.build_entail_wit_5"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def DerivedNamesSig.sepcon_def
  subgoal for l arr n K st old i
    apply (intro allI impI)
    subgoal premises H for h
    proof -
      show ?thesis
      using H(11)
      apply (simp only: Set.mem_Collect_eq)
      apply (elim exE conjE)
      subgoal premises R for hs ha
      proof -
      have LA: "Zlength l = n"
        using rules.IntArray.full_Zlength[of arr n l] R(3)
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by (auto split: if_splits)
      have LS: "Zlength old = n*K"
        using rules.IntArray.full_Zlength[of st "n*K" "replace_Znth (i*K) (Znth i l 0) old"] R(2)
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
          replace_Znth_def replace_nth_def by (auto split: if_splits)
      have P: "STBasePrefix l (replace_Znth (i*K) (Znth i l 0) old) K n (i+1)"
        by (rule worker_STBasePrefix_write_base_step[OF LA LS]; use H in linarith)
      have JC: "FunAssertion.SL.join ha hs h"
        by (rule FunAssertion.SL.join_comm[OF R(1)])
      show ?thesis
        using H(1-10) P R(2,3) JC by (intro exI[where x="replace_Znth (i*K) (Znth i l 0) old"]; auto)
      qed
      done
    qed
    done
  done

lemma proof_of_build_entail_wit_6 [rmq_goal_vc_proofs]: "vc.build_entail_wit_6"
  apply (rule disjI2)
  using proof_of_build_entail_wit_6_split_goal_1
    proof_of_build_entail_wit_6_split_goal_2 proof_of_build_entail_wit_6_split_goal_3
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by simp

lemma proof_of_build_entail_wit_7 [rmq_goal_vc_proofs]: "vc.build_entail_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n K st j half len
  proof -
    note S1 = proof_of_build_entail_wit_7_split_goal_1[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len]]
    have Q1: "rmq_lib.STLevelPrefix l st K n j 0" by (rule S1[rule_format (no_asm), OF H])
    show ?thesis using Q1
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_build_entail_wit_8 [rmq_goal_vc_proofs]: "vc.build_entail_wit_8"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    note S1 = proof_of_build_entail_wit_8_split_goal_1[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q1: "i*K+j < n*K" by (rule S1[rule_format (no_asm), OF H])
    note S2 = proof_of_build_entail_wit_8_split_goal_2[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q2: "(i+half)*K+j-1 < n*K" by (rule S2[rule_format (no_asm), OF H])
    note S3 = proof_of_build_entail_wit_8_split_goal_3[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q3: "0 \<le> (i+half)*K+j-1" by (rule S3[rule_format (no_asm), OF H])
    note S4 = proof_of_build_entail_wit_8_split_goal_4[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q4: "i*K+j-1 < n*K" by (rule S4[rule_format (no_asm), OF H])
    show ?thesis using Q1 Q2 Q3 Q4
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_build_entail_wit_9_1 [rmq_goal_vc_proofs]: "vc.build_entail_wit_9_1"
  apply (rule disjI1)
  apply (intro allI impI)
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for l arr n K stp st j half len i m
  proof -
    let ?a = "Znth (i*K+j-1) st 0"
    let ?b = "Znth ((i+half)*K+j-1) st 0"
    let ?xs = "replace_Znth (i*K+j) ?a st"
    note FL = rules.IntArray.full_Zlength[where x=stp and n="n*K" and xs="?xs"]
    have LENGTH_NEW: "Zlength ?xs = n*K"
      using FL H(21)
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def
      by (blast 6)
    have LENGTH: "Zlength st = n*K"
      using LENGTH_NEW by (simp add: Positional.replace_Znth_def Positional.replace_nth_def)
    have IDX: "0 \<le> i*K+j \<and> i*K+j < Zlength st" using H(17,18) LENGTH by simp
    have HP: "0 < Power2 (j-1)" by (rule Power2_pos; use H(7) in linarith)
    have DOUBLE: "Power2 j = Power2 (j-1)+Power2 (j-1)" by (rule Power2_sub1_double[OF H(7)])
    have B1: "0 \<le> i \<and> 0 \<le> j-1 \<and> j-1 < j \<and> i+Power2 (j-1) \<le> n"
      using H(7,10,11,12) HP DOUBLE by linarith
    have B2: "0 \<le> i+half \<and> 0 \<le> j-1 \<and> j-1 < j \<and> i+half+Power2 (j-1) \<le> n"
      using H(7,9,10,11,12) HP DOUBLE by linarith
    have C1: "STCellRangeMax l st K i (j-1)"
      using spec[OF spec[OF H(19)[unfolded STBuiltBeforeLevel_def], of i], of "j-1"] B1 by (blast 6)
    have C2: "STCellRangeMax l st K (i+half) (j-1)"
      using spec[OF spec[OF H(19)[unfolded STBuiltBeforeLevel_def], of "i+half"], of "j-1"] B2 by (blast 6)
    have CMP: "?a \<ge> ?b" using H(1) by simp
    have AE: "?a = Znth (i*K+(j-1)) st 0" by (simp add: algebra_simps)
    have BE: "?b = Znth ((i+half)*K+(j-1)) st 0" by (simp add: algebra_simps)
    have P: "STLevelPrefix l ?xs K n j (i+1)"
      by (rule STLevelPrefix_extend_by_left_max[OF H(7,8,9) IDX AE BE CMP H(20) C1 C2])
    have B: "STBuiltBeforeLevel l ?xs K n j"
      by (rule lower_levels_update__build[OF H(19,11,7,8)])
    have PN: "0 < Power2 j" by (rule Power2_pos; use H(7) in linarith)
    have IN: "0 \<le> i+1" "i+1 \<le> n" using PN H(10,11,12) by linarith+
    show ?thesis
      unfolding DerivedNamesSig.exp_def
      apply (simp only: mem_Collect_eq)
      apply (rule exI[where x="?xs"])
      using H(2-10,21) IN P B
      unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.sepcon_def
      by (auto intro: FunAssertion.SL.join_comm)
  qed
  done

lemma proof_of_build_entail_wit_9_2 [rmq_goal_vc_proofs]: "vc.build_entail_wit_9_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    note S1 = proof_of_build_entail_wit_9_2_split_goal_1[
      THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st],
      THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    note S2 = proof_of_build_entail_wit_9_2_split_goal_2[
      THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st],
      THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    note S3 = proof_of_build_entail_wit_9_2_split_goal_3[
      THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st],
      THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have P: "STLevelPrefix l (replace_Znth (i*K+j) (Znth ((i+half)*K+j-1) st 0) st) K n j (i+1)"
      by (rule S1[rule_format (no_asm), OF H])
    have B: "STBuiltBeforeLevel l (replace_Znth (i*K+j) (Znth ((i+half)*K+j-1) st 0) st) K n j"
      by (rule S2[rule_format (no_asm), OF H])
    have IN: "i+1 \<le> n" by (rule S3[rule_format (no_asm), OF H])
    show ?thesis using P B IN
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by auto
  qed
  done

lemma proof_of_build_entail_wit_10 [rmq_goal_vc_proofs]: "vc.build_entail_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n K st j half len i
  proof -
    note S1 = proof_of_build_entail_wit_10_split_goal_1[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q1: "rmq_lib.STBuiltBeforeLevel l st K n (j+1)" by (rule S1[rule_format (no_asm), OF H])
    note S2 = proof_of_build_entail_wit_10_split_goal_2[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q2: "len*2 = rmq_lib.Power2 (j+1)" by (rule S2[rule_format (no_asm), OF H])
    note S3 = proof_of_build_entail_wit_10_split_goal_3[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len], THEN spec[where x=i]]
    have Q3: "len = rmq_lib.Power2 ((j+1)-1)" by (rule S3[rule_format (no_asm), OF H])
    show ?thesis using Q1 Q2 Q3
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_build_return_wit_1 [rmq_goal_vc_proofs]: "vc.build_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l n K st j half len
  proof -
    note S1 = proof_of_build_return_wit_1_split_goal_1[ THEN spec[where x=l], THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=st], THEN spec[where x=j], THEN spec[where x=half], THEN spec[where x=len]]
    have Q1: "rmq_lib.STBuilt l st K n" by (rule S1[rule_format (no_asm), OF H])
    show ?thesis using Q1
      by (auto simp: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def)
  qed
  done

lemma proof_of_query_entail_wit_1 [rmq_goal_vc_proofs]: "vc.query_entail_wit_1"
  apply (rule disjI2)
  using proof_of_query_entail_wit_1_split_goal_1
  unfolding DerivedNamesSig.derivable1_def
    DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by simp

lemma proof_of_query_entail_wit_2 [rmq_goal_vc_proofs]: "vc.query_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l st_l n K left right len k pow
  proof -
    note S1 = proof_of_query_entail_wit_2_split_goal_1[rule_format, OF H]
    note S2 = proof_of_query_entail_wit_2_split_goal_2[rule_format, OF H]
    show ?thesis using S1 S2
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_query_entail_wit_3 [rmq_goal_vc_proofs]: "vc.query_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l st_l n K left right len k pow
  proof -
    note S1 = proof_of_query_entail_wit_3_split_goal_1[rule_format, OF H]
    note S2 = proof_of_query_entail_wit_3_split_goal_2[rule_format, OF H]
    note S3 = proof_of_query_entail_wit_3_split_goal_3[rule_format, OF H]
    show ?thesis using S1 S2 S3
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by simp
  qed
  done

lemma proof_of_query_return_wit_1 [rmq_goal_vc_proofs]: "vc.query_return_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l st n K left right len k pow
  proof -
    note S = proof_of_query_return_wit_1_split_goal_1
    note T = S[THEN spec[where x=l], THEN spec[where x=st],
      THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=left],
      THEN spec[where x=right], THEN spec[where x=len], THEN spec[where x=k], THEN spec[where x=pow]]
    have P: "RangeMaxValue l left (right+1) (Znth ((right-pow+1)*K+k) st 0)"
      by (rule T[rule_format, OF H])
    show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def P)
  qed
  done

lemma proof_of_query_return_wit_2 [rmq_goal_vc_proofs]: "vc.query_return_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for l st n K left right len k pow
  proof -
    note S = proof_of_query_return_wit_2_split_goal_1
    note T = S[THEN spec[where x=l], THEN spec[where x=st],
      THEN spec[where x=n], THEN spec[where x=K], THEN spec[where x=left],
      THEN spec[where x=right], THEN spec[where x=len], THEN spec[where x=k], THEN spec[where x=pow]]
    have P: "RangeMaxValue l left (right+1) (Znth (left*K+k) st 0)"
      by (rule T[rule_format, OF H])
    show ?thesis
      by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def P)
  qed
  done

end

end


