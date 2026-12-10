theory array2_char_strategy_proof
  imports array2_char_strategy_goal
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: array2_char_strategy_goal.array2_char_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_array2_char_strategy1 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy1"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sj sm si sn p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    show ?thesis
      apply (prop_apply rule: CharArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: CharArray2.full_split_to_missing_i[OF bi])
          apply (simp only: CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def row mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: CharArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreCharAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_char_strategy6 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy6"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sj sm si sn p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    show ?thesis
      apply (prop_apply rule: CharArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: CharArray2.full_split_to_missing_i[OF bi])
          apply (simp only: CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def row mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: CharArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreCharAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_char_strategy7 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy7"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sw sm sn si sj p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" and bj: "0 \<le> sj" "sj < sm"
      using H by auto
    have sw: "sw = sm" using H by auto
    show ?thesis
      apply (prop_apply rule: CharArray2.full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = sn" using L by auto
        have ib: "si < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat si < length rows" using bi(1) ib by simp
        have row: "Znth si rows [] = Znth si rows d"
          by (simp add: Znth_def bi(1) nb)
        show ?thesis
          apply (sep_apply rule: CharArray2.full_split_to_missing_i[OF bi])
          apply (simp only: CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def row sw mult.assoc mult.commute mult.left_commute)
          apply (sep_apply rule: CharArray.full_split_to_missing_i[OF bj, where d=0])
          apply (unfold StoreCharAsElement_Internal.storeA_def Array2Lib_Operations_Internal.row_addr_def)
          apply (simp only: algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule qcp_forall_right)
          apply (subst qcp_automation_wand_sepcon_adjoint)
          apply pureIntros_without_rename
          apply qcp_poly_store_step
          apply (simp add: algebra_simps)
          apply cancel
          done
      qed
      done
  qed
  done

lemma proof_of_array2_char_strategy4 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy4"
  apply (intro allI)
  apply normalize
  apply (rule qcp_forall_right)
  apply (subst qcp_automation_wand_sepcon_adjoint)
  apply pureIntros_without_rename
  apply (simp only:)
  apply cancel
  done

lemma proof_of_array2_char_strategy5 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy5"
  apply (intro allI)
  apply normalize
  apply (subst qcp_automation_wand_sepcon_adjoint)
  apply normalize
  apply cancel
  done

lemma proof_of_array2_char_strategy2 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy2"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for si sn sm p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" using H by auto
    show ?thesis
      apply (simp only: CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def mult.assoc mult.commute mult.left_commute)
      apply (sep_apply_right rule: CharArray2.missing_i_merge_to_full[OF bi, where row="Znth si rows d" and rows=rows, unfolded CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def, simplified mult.assoc mult.commute mult.left_commute Positional.replace_Znth_Znth])
      apply (simp only: algebra_simps)
      apply normalize
      apply sepcon_assoc_change
      apply cancel
      apply cancel
      apply (subst qcp_automation_wand_sepcon_adjoint)
      apply normalize
      apply cancel
      done
  qed
  done

lemma proof_of_array2_char_strategy8 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy8"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for sw sm sn si p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" using H by auto
    have sw: "sw = sm" using H by auto
    show ?thesis
      apply (simp only: sw CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def mult.assoc mult.commute mult.left_commute)
      apply (sep_apply_right rule: CharArray2.missing_i_merge_to_full[OF bi, where row="Znth si rows d" and rows=rows, unfolded CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def, simplified mult.assoc mult.commute mult.left_commute Positional.replace_Znth_Znth])
      apply (simp only: algebra_simps)
      apply normalize
      apply sepcon_assoc_change
      apply cancel
      apply cancel
      apply (subst qcp_automation_wand_sepcon_adjoint)
      apply normalize
      apply cancel
      done
  qed
  done

lemma proof_of_array2_char_strategy9 [array2_char_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_char_strategy9"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for si sn sm p rows d
  proof -
    have bi: "0 \<le> si" "si < sn" using H by auto
    show ?thesis
      apply (simp only: CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def mult.assoc mult.commute mult.left_commute)
      apply (sep_apply_right rule: CharArray2.missing_i_merge_to_full[OF bi, where row="Znth si rows d" and rows=rows, unfolded CharArray2.row_addr_def StoreCharAsElement_Internal.sizeA_def Array2Lib_Operations_Internal.row_addr_def, simplified mult.assoc mult.commute mult.left_commute Positional.replace_Znth_Znth])
      apply (simp only: algebra_simps)
      apply normalize
      apply sepcon_assoc_change
      apply cancel
      apply cancel
      apply (subst qcp_automation_wand_sepcon_adjoint)
      apply normalize
      apply cancel
      done
  qed
  done

end

end
