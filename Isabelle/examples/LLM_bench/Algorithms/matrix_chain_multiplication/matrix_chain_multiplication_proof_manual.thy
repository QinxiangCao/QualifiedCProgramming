theory matrix_chain_multiplication_proof_manual
  imports matrix_chain_multiplication_goal matrix_chain_multiplication_proof_auto

  matrix_chain_multiplication_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: matrix_chain_multiplication_goal.matrix_chain_multiplication_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

lemma proof_of_matrixChainMinCost_entail_wit_1_split_goal_1: "vc.matrixChainMinCost_entail_wit_1_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by simp

lemma proof_of_matrixChainMinCost_entail_wit_1_split_goal_2: "vc.matrixChainMinCost_entail_wit_1_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def Positional.Zlength_def by simp

lemma proof_of_matrixChainMinCost_entail_wit_1_split_goal_spatial: "vc.matrixChainMinCost_entail_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises A for dims n
  proof -
    have NN: "0 \<le> n*n" using A by (intro mult_nonneg_nonneg) linarith+
    have U: "n*n \<le> 64"
    proof -
      have "n*n \<le> 8*8" by (rule mult_mono) (use A in linarith)+
      then show ?thesis by simp
    qed
    show ?thesis by (rule IntArray.undef_full_split_to_undef_seg[OF NN U])
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_2_split_goal_1: "vc.matrixChainMinCost_entail_wit_2_split_goal_1"
  by simp

lemma proof_of_matrixChainMinCost_entail_wit_2_split_goal_2: "vc.matrixChainMinCost_entail_wit_2_split_goal_2"
  unfolding Positional.Zlength_def by simp

lemma proof_of_matrixChainMinCost_entail_wit_3_split_goal_1: "vc.matrixChainMinCost_entail_wit_3_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ds n cs i
  proof -
    have I: "i = n*n" using H(1,6) by linarith
    have LEN: "Zlength cs = n*n" using H(10) I by simp
    have ZERO: "Znth index cs 0 = 0" for index
      using H(11) unfolding list_all_iff Positional.Znth_def
      by (auto intro: nth_mem)
    have Z: "MatrixChainZeroPrefix cs (n*n)"
      unfolding MatrixChainZeroPrefix_def using LEN ZERO by blast
    have DONE: "MatrixChainLengthsDone ds cs n 2"
      by (rule matrix_chain_zero_table_lengths_done__initialization[OF H(2) H(4) Z])
    show ?thesis using DONE
      unfolding MatrixChainLengthsDone_def MatrixChainLengthsComplete_def by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_3_split_goal_2: "vc.matrixChainMinCost_entail_wit_3_split_goal_2"
  by (intro allI impI; simp only: list_all_iff; auto)

lemma proof_of_matrixChainMinCost_entail_wit_3_split_goal_3: "vc.matrixChainMinCost_entail_wit_3_split_goal_3"
  by (intro allI impI; simp only: list_all_iff; auto)

lemma proof_of_matrixChainMinCost_entail_wit_4_split_goal_1: "vc.matrixChainMinCost_entail_wit_4_split_goal_1"
  unfolding MatrixChainLeftComplete_def by auto

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_1: "vc.matrixChainMinCost_entail_wit_5_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left+len" "left+len < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(12) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_2: "vc.matrixChainMinCost_entail_wit_5_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left+len" "left+len < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(11) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_3: "vc.matrixChainMinCost_entail_wit_5_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left+1" "left+1 < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(12) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_4: "vc.matrixChainMinCost_entail_wit_5_split_goal_4"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left+1" "left+1 < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(11) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_5: "vc.matrixChainMinCost_entail_wit_5_split_goal_5"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left" "left < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(12) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_6: "vc.matrixChainMinCost_entail_wit_5_split_goal_6"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have I: "0 \<le> left" "left < Zlength dims" using H(1,4,6,8) by linarith+
    show ?thesis using nth_property__base_bounds_release[OF H(11) I] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_7: "vc.matrixChainMinCost_entail_wit_5_split_goal_7"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> (left+1)*n+(left+len-1) \<and> (left+1)*n+(left+len-1) < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> (left+1)*n+(left+len-1)" "(left+1)*n+(left+len-1) < n*n" using R by blast+
    have J: "0 \<le> (left+1)*n+(left+len-1)" "(left+1)*n+(left+len-1) < Zlength cost" using I H(5) by simp_all
    show ?thesis using nth_property__base_bounds_release[OF H(14) J] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_8: "vc.matrixChainMinCost_entail_wit_5_split_goal_8"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> (left+1)*n+(left+len-1) \<and> (left+1)*n+(left+len-1) < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> (left+1)*n+(left+len-1)" "(left+1)*n+(left+len-1) < n*n" using R by blast+
    have J: "0 \<le> (left+1)*n+(left+len-1)" "(left+1)*n+(left+len-1) < Zlength cost" using I H(5) by simp_all
    show ?thesis using nth_property__base_bounds_release[OF H(13) J] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_9: "vc.matrixChainMinCost_entail_wit_5_split_goal_9"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> left*n+left \<and> left*n+left < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> left*n+left" "left*n+left < n*n" using R by blast+
    have J: "0 \<le> left*n+left" "left*n+left < Zlength cost" using I H(5) by simp_all
    show ?thesis using nth_property__base_bounds_release[OF H(14) J] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_10: "vc.matrixChainMinCost_entail_wit_5_split_goal_10"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> left*n+left \<and> left*n+left < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> left*n+left" "left*n+left < n*n" using R by blast+
    have J: "0 \<le> left*n+left" "left*n+left < Zlength cost" using I H(5) by simp_all
    show ?thesis using nth_property__base_bounds_release[OF H(13) J] by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_11: "vc.matrixChainMinCost_entail_wit_5_split_goal_11"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> (left+1)*n+(left+len-1) \<and> (left+1)*n+(left+len-1) < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> (left+1)*n+(left+len-1)" "(left+1)*n+(left+len-1) < n*n" using R by blast+
    show ?thesis by (rule I(2))
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_5_split_goal_12: "vc.matrixChainMinCost_entail_wit_5_split_goal_12"
  apply (intro allI impI)
  subgoal premises H for dims n cost len left
  proof -
    have R: "0 \<le> left*n+left \<and> left*n+left < n*n"
      by (rule row_index__base_bounds_release) (use H(1,2,6,8) in linarith)+
    have I: "0 \<le> left*n+left" "left*n+left < n*n" using R by blast+
    show ?thesis by (rule I(2))
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_6_split_goal_1: "vc.matrixChainMinCost_entail_wit_6_split_goal_1"
  unfolding MatrixChainSplitMinimum_def MatrixChainLeftComplete_def
    MatrixChainSplitCandidate_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def
  by (intro allI impI; auto; presburger)

lemma proof_of_matrixChainMinCost_entail_wit_6_split_goal_2: "vc.matrixChainMinCost_entail_wit_6_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi
  proof -
    have D: "MatrixChainDimensionsBounded ds n"
      by (rule dimensions_bounded__candidate_update[OF H(20) H(33) H(34)])
    have C: "MatrixChainLengthsComplete ds tab n len"
      using H(38) unfolding MatrixChainLeftComplete_def by blast
    show ?thesis
      by (rule candidate_upper_bound__candidate_update[where len=len and k=lo and hi="lo+len-1", OF H(1,2,3,4,5,6) refl _ _ D C])
        (use H(3) in linarith)+
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_1: "vc.matrixChainMinCost_entail_wit_7_split_goal_1"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((>=) 100) ds" using prems by blast
    have ge: "0 \<le> ((l + len) - 1) + 1" using prems by linarith
    have lt: "((l + len) - 1) + 1 < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_2: "vc.matrixChainMinCost_entail_wit_7_split_goal_2"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((<=) 1) ds" using prems by blast
    have ge: "0 \<le> ((l + len) - 1) + 1" using prems by linarith
    have lt: "((l + len) - 1) + 1 < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_3: "vc.matrixChainMinCost_entail_wit_7_split_goal_3"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((>=) 100) ds" using prems by blast
    have ge: "0 \<le> k+1" using prems by linarith
    have lt: "k+1 < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_4: "vc.matrixChainMinCost_entail_wit_7_split_goal_4"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((<=) 1) ds" using prems by blast
    have ge: "0 \<le> k+1" using prems by linarith
    have lt: "k+1 < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_5: "vc.matrixChainMinCost_entail_wit_7_split_goal_5"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((>=) 100) ds" using prems by blast
    have ge: "0 \<le> l" using prems by linarith
    have lt: "l < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_6: "vc.matrixChainMinCost_entail_wit_7_split_goal_6"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ai: "list_all ((<=) 1) ds" using prems by blast
    have ge: "0 \<le> l" using prems by linarith
    have lt: "l < Zlength ds" using prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_7: "vc.matrixChainMinCost_entail_wit_7_split_goal_7"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> (k+1)*n+((l+len)-1) \<and> (k+1)*n+((l+len)-1) < n*n"
      using row_index__base_bounds_release[OF nb kb(3,4) rb] .
    have ai: "list_all ((>=) 7000000) cs" using prems by blast
    have ge: "0 \<le> (k+1)*n+((l+len)-1)" using ix by blast
    have lt: "(k+1)*n+((l+len)-1) < Zlength cs" using ix prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_8: "vc.matrixChainMinCost_entail_wit_7_split_goal_8"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> (k+1)*n+((l+len)-1) \<and> (k+1)*n+((l+len)-1) < n*n"
      using row_index__base_bounds_release[OF nb kb(3,4) rb] .
    have ai: "list_all ((<=) 0) cs" using prems by blast
    have ge: "0 \<le> (k+1)*n+((l+len)-1)" using ix by blast
    have lt: "(k+1)*n+((l+len)-1) < Zlength cs" using ix prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_9: "vc.matrixChainMinCost_entail_wit_7_split_goal_9"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> l*n+k \<and> l*n+k < n*n"
      using row_index__base_bounds_release[OF nb lb kb(1,2)] .
    have ai: "list_all ((>=) 7000000) cs" using prems by blast
    have ge: "0 \<le> l*n+k" using ix by blast
    have lt: "l*n+k < Zlength cs" using ix prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_10: "vc.matrixChainMinCost_entail_wit_7_split_goal_10"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> l*n+k \<and> l*n+k < n*n"
      using row_index__base_bounds_release[OF nb lb kb(1,2)] .
    have ai: "list_all ((<=) 0) cs" using prems by blast
    have ge: "0 \<le> l*n+k" using ix by blast
    have lt: "l*n+k < Zlength cs" using ix prems by linarith
    show ?thesis using nth_property__base_bounds_release[OF ai ge lt] .
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_11: "vc.matrixChainMinCost_entail_wit_7_split_goal_11"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> (k+1)*n+((l+len)-1) \<and> (k+1)*n+((l+len)-1) < n*n"
      using row_index__base_bounds_release[OF nb kb(3,4) rb] .
    show ?thesis using ix by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7_split_goal_12: "vc.matrixChainMinCost_entail_wit_7_split_goal_12"
  apply (intro allI impI)
  subgoal premises prems for ds n cs len l r k best
  proof -
    have nb: "1 \<le> n" and lb: "0 \<le> l" "l < n"
      and kb: "0 \<le> k" "k < n" "0 \<le> k+1" "k+1 < n"
      and rb: "0 \<le> (l+len)-1" "(l+len)-1 < n"
      using prems by linarith+
    have ix: "0 \<le> l*n+k \<and> l*n+k < n*n"
      using row_index__base_bounds_release[OF nb lb kb(1,2)] .
    show ?thesis using ix by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_8_split_goal_1: "vc.matrixChainMinCost_entail_wit_8_split_goal_1"
  unfolding MatrixChainSplitCandidate_def
  by simp

lemma proof_of_matrixChainMinCost_entail_wit_8_split_goal_2: "vc.matrixChainMinCost_entail_wit_8_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi k best
  proof -
    have D: "MatrixChainDimensionsBounded ds n"
      by (rule dimensions_bounded__candidate_update[OF H(24) H(37) H(38)])
    have C: "MatrixChainLengthsComplete ds tab n len"
      using H(42) unfolding MatrixChainSplitMinimum_def MatrixChainLeftComplete_def by blast
    have K: "lo \<le> k" using H(10) by linarith
    have KH: "k < lo+len-1" using H(7,11) by linarith
    show ?thesis
      by (rule candidate_upper_bound__candidate_update[where len=len and k=k and hi="lo+len-1", OF H(1,2,3,4,5,6) refl K KH D C])
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_9_1_split_goal_1: "vc.matrixChainMinCost_entail_wit_9_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b c
  proof -
    have K: "lo \<le> k" using H(11) by linarith
    have C: "MatrixChainSplitCandidate d t n lo (lo+len-1) k c"
      using H(24) H(8) by simp
    have P: "MatrixChainSplitProgress d t n n len lo k b"
      using H(26) minimum_progress_bridge__candidate_update[OF H(25)] by blast
    have N: "MatrixChainSplitProgress d t n n len lo (k+1) c"
      by (rule matrix_chain_split_progress_better__min_update[OF K H(1) C P])
    show ?thesis using N minimum_progress_bridge__candidate_update[OF H(25)] by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_9_2_split_goal_1: "vc.matrixChainMinCost_entail_wit_9_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b c
  proof -
    have K: "lo \<le> k" using H(11) by linarith
    have C: "MatrixChainSplitCandidate d t n lo (lo+len-1) k c"
      using H(24) H(8) by simp
    have P: "MatrixChainSplitProgress d t n n len lo k b"
      using H(26) minimum_progress_bridge__candidate_update[OF H(25)] by blast
    have N: "MatrixChainSplitProgress d t n n len lo (k+1) b"
      by (rule matrix_chain_split_progress_not_better__min_update[OF K H(1) C P])
    show ?thesis using N minimum_progress_bridge__candidate_update[OF H(25)] by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_10_split_goal_1: "vc.matrixChainMinCost_entail_wit_10_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b
  proof -
    have EQ: "k=hi" using H(1,12) by linarith
    have DIM: "hi+1 < Zlength d" using H(10,15) by linarith
    have P: "MatrixChainSplitProgress d t n n len lo hi b"
      using H(23) EQ minimum_progress_bridge__candidate_update[OF H(22)] by blast
    have M: "MatrixChainIntervalMinimum d lo hi b"
      by (rule matrix_chain_split_progress_complete__min_update[OF H(4) H(6) H(8) H(10) DIM P])
    show ?thesis using M H(8) by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_10_split_goal_2: "vc.matrixChainMinCost_entail_wit_10_split_goal_2"
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b
  proof -
    have EQ: "k=lo+len-1" using H(1,8,12) by linarith
    show ?thesis using H(23) EQ by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_10_split_goal_3: "vc.matrixChainMinCost_entail_wit_10_split_goal_3"
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b
  proof -
    have L: "lo \<le> n-1" using H(4,7) by linarith
    have MUL: "lo*n \<le> (n-1)*n" by (rule mult_right_mono[OF L]) (use H(2) in linarith)
    show ?thesis using MUL H(8,10) by (simp add: algebra_simps; linarith)
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_11_split_goal_1: "vc.matrixChainMinCost_entail_wit_11_split_goal_1"
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi best
  proof -
    have OLD: "MatrixChainLeftComplete ds tab n len lo"
      using H(22) unfolding MatrixChainSplitMinimum_def by blast
    have UPDATE: "MatrixChainLeftComplete ds (replace_Znth (lo*n+hi) best tab) n len (lo+1)"
      by (rule complete_cell_update__candidate_update[OF H(1,3,4,5,6,7,15) OLD H(23)])
    show ?thesis using UPDATE H(7) by simp
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_11_split_goal_2: "vc.matrixChainMinCost_entail_wit_11_split_goal_2"
  unfolding replace_Znth_def replace_nth_def
  by (intro allI impI; simp only: list_all_iff; blast dest: set_update_subset_insert[THEN subsetD])

lemma proof_of_matrixChainMinCost_entail_wit_11_split_goal_3: "vc.matrixChainMinCost_entail_wit_11_split_goal_3"
  unfolding replace_Znth_def replace_nth_def
  by (intro allI impI; simp only: list_all_iff; blast dest: set_update_subset_insert[THEN subsetD])

lemma proof_of_matrixChainMinCost_entail_wit_11_split_goal_4: "vc.matrixChainMinCost_entail_wit_11_split_goal_4"
  unfolding replace_Znth_def replace_nth_def by simp

lemma proof_of_matrixChainMinCost_entail_wit_12_split_goal_1: "vc.matrixChainMinCost_entail_wit_12_split_goal_1"
  by (intro allI impI; rule lengths_advance__base_bounds_release; assumption)

lemma proof_of_matrixChainMinCost_entail_wit_13_split_goal_1: "vc.matrixChainMinCost_entail_wit_13_split_goal_1"
  apply (intro allI impI)
  subgoal premises H
  proof -
    show ?thesis using H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto intro: lengths_result__base_bounds_release)
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_13_split_goal_spatial: "vc.matrixChainMinCost_entail_wit_13_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises H for ds n table len
  proof -
    have nonneg: "0 \<le> n" using H(2) by linarith
    have step: "n*n \<le> 8*n" by (rule mult_right_mono[OF H(3) nonneg])
    have limit: "8*n \<le> 8*8" using H(3) by linarith
    have bound: "0 \<le> n*n" "n*n \<le> 64"
      using step limit by auto
    let ?address = "(cenv_variable_address SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance ''cost'')"
    note forget_full = IntArray.full_to_undef_full[of ?address "n*n" table,
      unfolded DerivedNamesSig.derivable1_def]
    note forget_seg = IntArray.undef_full_to_undef_seg[of ?address "n*n",
      unfolded DerivedNamesSig.derivable1_def]
    note merge = IntArray.undef_seg_merge_to_undef_full[OF bound, of ?address,
      simplified, unfolded DerivedNamesSig.derivable1_def]
    show ?thesis using forget_full forget_seg merge
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_1 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_1_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_1_split_goal_2[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_1_split_goal_spatial[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_2 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_2_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_2_split_goal_2[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_3 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_3"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_3_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_3_split_goal_2[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_3_split_goal_3[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_4 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_4"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_4_split_goal_1[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_5 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_5"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_5_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_2[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_3[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_4[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_5[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_6[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_7[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_8[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_9[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_10[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_11[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_5_split_goal_12[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_6 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_6"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi
  proof -
    note S1 = proof_of_matrixChainMinCost_entail_wit_6_split_goal_1[THEN spec[where x=ds], THEN spec[where x=n], THEN spec[where x=tab], THEN spec[where x=len], THEN spec[where x=lo], THEN spec[where x=hi], rule_format]
    note S2 = proof_of_matrixChainMinCost_entail_wit_6_split_goal_2[THEN spec[where x=ds], THEN spec[where x=n], THEN spec[where x=tab], THEN spec[where x=len], THEN spec[where x=lo], THEN spec[where x=hi], rule_format]
    show ?thesis using S1[OF H] S2[OF H]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_7 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_7"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_7_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_2[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_3[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_4[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_5[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_6[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_7[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_8[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_9[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_10[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_11[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_7_split_goal_12[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_8 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_8"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi k best
  proof -
    note S1 = proof_of_matrixChainMinCost_entail_wit_8_split_goal_1[THEN spec[where x=ds], THEN spec[where x=n], THEN spec[where x=tab], THEN spec[where x=len], THEN spec[where x=lo], THEN spec[where x=hi], THEN spec[where x=k], THEN spec[where x=best], rule_format]
    note S2 = proof_of_matrixChainMinCost_entail_wit_8_split_goal_2[THEN spec[where x=ds], THEN spec[where x=n], THEN spec[where x=tab], THEN spec[where x=len], THEN spec[where x=lo], THEN spec[where x=hi], THEN spec[where x=k], THEN spec[where x=best], rule_format]
    show ?thesis using S1[OF H] S2[OF H]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_9_1 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_9_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b c
  proof -
    note S0 = proof_of_matrixChainMinCost_entail_wit_9_1_split_goal_1
    note S0 = S0[THEN spec, of d]
    note S0 = S0[THEN spec, of n]
    note S0 = S0[THEN spec, of t]
    note S0 = S0[THEN spec, of len]
    note S0 = S0[THEN spec, of lo]
    note S0 = S0[THEN spec, of hi]
    note S0 = S0[THEN spec, of k]
    note S0 = S0[THEN spec, of b]
    note S0 = S0[THEN spec, of c]
    have N: "MatrixChainSplitMinimum d t n n len lo (k+1) c"
      using S0 H by blast
    show ?thesis using N H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_9_2 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_9_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b c
  proof -
    note S0 = proof_of_matrixChainMinCost_entail_wit_9_2_split_goal_1
    note S0 = S0[THEN spec, of d]
    note S0 = S0[THEN spec, of n]
    note S0 = S0[THEN spec, of t]
    note S0 = S0[THEN spec, of len]
    note S0 = S0[THEN spec, of lo]
    note S0 = S0[THEN spec, of hi]
    note S0 = S0[THEN spec, of k]
    note S0 = S0[THEN spec, of b]
    note S0 = S0[THEN spec, of c]
    have N: "MatrixChainSplitMinimum d t n n len lo (k+1) b"
      using S0 H by blast
    show ?thesis using N H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_10 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_10"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for d n t len lo hi k b
  proof -
    note S0 = proof_of_matrixChainMinCost_entail_wit_10_split_goal_1
    note S0 = S0[THEN spec, of d]
    note S0 = S0[THEN spec, of n]
    note S0 = S0[THEN spec, of t]
    note S0 = S0[THEN spec, of len]
    note S0 = S0[THEN spec, of lo]
    note S0 = S0[THEN spec, of hi]
    note S0 = S0[THEN spec, of k]
    note S0 = S0[THEN spec, of b]
    note S1 = proof_of_matrixChainMinCost_entail_wit_10_split_goal_2
    note S1 = S1[THEN spec, of d]
    note S1 = S1[THEN spec, of n]
    note S1 = S1[THEN spec, of t]
    note S1 = S1[THEN spec, of len]
    note S1 = S1[THEN spec, of lo]
    note S1 = S1[THEN spec, of hi]
    note S1 = S1[THEN spec, of k]
    note S1 = S1[THEN spec, of b]
    note S2 = proof_of_matrixChainMinCost_entail_wit_10_split_goal_3
    note S2 = S2[THEN spec, of d]
    note S2 = S2[THEN spec, of n]
    note S2 = S2[THEN spec, of t]
    note S2 = S2[THEN spec, of len]
    note S2 = S2[THEN spec, of lo]
    note S2 = S2[THEN spec, of hi]
    note S2 = S2[THEN spec, of k]
    note S2 = S2[THEN spec, of b]
    have I: "MatrixChainIntervalMinimum d lo (lo+len-1) b" using S0 H by blast
    have M: "MatrixChainSplitMinimum d t n n len lo (lo+len-1) b" using S1 H by blast
    have B: "lo*n+(lo+len-1) < n*n" using S2 H by blast
    show ?thesis using I M B
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_11 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_11"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for ds n tab len lo hi best
  proof -
    have A: "MatrixChainLeftComplete ds (replace_Znth (lo*n+(lo+len-1)) best tab) n len (lo+1)"
      by (rule proof_of_matrixChainMinCost_entail_wit_11_split_goal_1[rule_format, OF H])
    have B: "list_all ((\<ge>) (7000000::int)) (replace_Znth (lo*n+(lo+len-1)) best tab)"
      by (rule proof_of_matrixChainMinCost_entail_wit_11_split_goal_2[rule_format, OF H])
    have C: "list_all ((\<le>) (0::int)) (replace_Znth (lo*n+(lo+len-1)) best tab)"
      by (rule proof_of_matrixChainMinCost_entail_wit_11_split_goal_3[rule_format, OF H])
    have D: "Zlength (replace_Znth (lo*n+(lo+len-1)) best tab)=n*n"
      by (rule proof_of_matrixChainMinCost_entail_wit_11_split_goal_4[rule_format, OF H])
    show ?thesis using A B C D
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def by auto
  qed
  done

lemma proof_of_matrixChainMinCost_entail_wit_12 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_12"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_12_split_goal_1[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

lemma proof_of_matrixChainMinCost_entail_wit_13 [matrix_chain_multiplication_goal_vc_proofs]: "vc.matrixChainMinCost_entail_wit_13"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H
  using proof_of_matrixChainMinCost_entail_wit_13_split_goal_1[rule_format, OF H]
    proof_of_matrixChainMinCost_entail_wit_13_split_goal_spatial[rule_format, OF H]
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by auto
  done

end

end

