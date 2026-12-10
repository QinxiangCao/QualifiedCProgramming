theory array2_ext_strategy_proof
  imports array2_ext_strategy_goal

  array2_ext_strategy_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: array2_ext_strategy_goal.array2_ext_strategy_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_array2_ext_strategy1 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy1"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for j m i n p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (ALL v::int. (TT && \<lceil>v = Array2.mixed_val (Znth i rows d) j\<rceil>\<^sub>p &&
            \<lceil>Array2.mixed_def (Znth i rows d) j\<rceil>\<^sub>p && emp) -*
            (TT && (emp ** poly_store FET_int (p+i*(m*4)+j*4) v)))"
          apply (rule mixed_read_cell__int_mixed_reads)
          by (simp add: ArrayLib_Operations_Internal.mixedstoreA.simps
            StoreIntAsElement_Internal.storeA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.DerivedPred_Operations_Internal.poly_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy2 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy2"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for j m i n p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (ALL v::int. (TT && \<lceil>v = Array2.mixed_val (Znth i rows d) j\<rceil>\<^sub>p &&
            \<lceil>Array2.mixed_def (Znth i rows d) j\<rceil>\<^sub>p && emp) -*
            (TT && (emp ** poly_store FET_int (p+i*(m*4)+j*4) v)))"
          apply (rule mixed_read_cell__int_mixed_reads)
          by (simp add: ArrayLib_Operations_Internal.mixedstoreA.simps
            StoreIntAsElement_Internal.storeA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.DerivedPred_Operations_Internal.poly_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy3 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy3"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for w m n i j p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    have width: "w = m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (ALL v::int. (TT && \<lceil>v = Array2.mixed_val (Znth i rows d) j\<rceil>\<^sub>p &&
            \<lceil>Array2.mixed_def (Znth i rows d) j\<rceil>\<^sub>p && emp) -*
            (TT && (emp ** poly_store FET_int (p+i*(m*4)+j*4) v)))"
          apply (rule mixed_read_cell__int_mixed_reads)
          by (simp add: ArrayLib_Operations_Internal.mixedstoreA.simps
            StoreIntAsElement_Internal.storeA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.DerivedPred_Operations_Internal.poly_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row width)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy4 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy4"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for j m i n p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (emp -* undef_store_int (p+i*(m*4)+j*4))"
          apply (rule mixed_write_cell__int_mixed_reads)
          using IntArray.mixedstoreA_to_undefstoreA[where x="p+i*(m*4)" and lo=j and a="Znth j (Znth i rows d) None"]
          by (simp add: DerivedNamesSig.derivable1_def subset_iff
            StoreIntAsElement_Internal.undefstoreA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy5 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy5"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for j m i n p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (emp -* undef_store_int (p+i*(m*4)+j*4))"
          apply (rule mixed_write_cell__int_mixed_reads)
          using IntArray.mixedstoreA_to_undefstoreA[where x="p+i*(m*4)" and lo=j and a="Znth j (Znth i rows d) None"]
          by (simp add: DerivedNamesSig.derivable1_def subset_iff
            StoreIntAsElement_Internal.undefstoreA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy6 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy6"
  apply (intro allI)
  apply pureIntros_without_rename
  subgoal premises H for w m n i j p rows d
  proof -
    have bi: "0 \<le> i" "i < n" and bj: "0 \<le> j" "j < m" using H by auto
    have width: "w = m" using H by auto
    show ?thesis
      apply (prop_apply rule: IntArray2.mixed_full_Zlength)
      apply pureIntros_without_rename
      subgoal premises L
      proof -
        have len: "Zlength rows = n" using L by auto
        have ib: "i < int (length rows)" using bi len unfolding Zlength_def by linarith
        have nb: "nat i < length rows" using bi(1) ib by simp
        have row: "Znth i rows [] = Znth i rows d" by (simp add: Znth_def bi(1) nb)
        have cell: "IntArray.mixedstoreA (p+i*(m*4)) j (Znth j (Znth i rows d) None) |--
          (emp -* undef_store_int (p+i*(m*4)+j*4))"
          apply (rule mixed_write_cell__int_mixed_reads)
          using IntArray.mixedstoreA_to_undefstoreA[where x="p+i*(m*4)" and lo=j and a="Znth j (Znth i rows d) None"]
          by (simp add: DerivedNamesSig.derivable1_def subset_iff
            StoreIntAsElement_Internal.undefstoreA_def c_layout_operations_Internal.sizeof_int
            CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def)
        show ?thesis
          apply (sep_apply rule: IntArray2.mixed_full_split_to_mixed_missing_i[OF bi])
          apply (simp only: IntArray2.row_addr_def StoreIntAsElement_Internal.sizeA_def row width)
          apply (sep_apply rule: IntArray.mixed_full_split_to_mixed_missing_i[OF bj, where d=None])
          apply (simp only: Array2Lib_Operations_Internal.row_addr_def
            c_layout_operations_Internal.sizeof_int algebra_simps)
          apply normalize
          apply cancel
          apply cancel
          apply (rule cell[simplified algebra_simps])
          done
      qed
      done
  qed
  done

lemma proof_of_array2_ext_strategy13 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy13"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions)
  apply (rule guarded_conversion__array_conversions)
  apply (rule Array2Convert.int_mixed_full_to_full)
  done

lemma proof_of_array2_ext_strategy14 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy14"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions
      wand_emp__array_conversions)
  apply (rule IntArray2.mixed_full_to_undef_full)
  done

lemma proof_of_array2_ext_strategy15 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy15"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions
      wand_emp__array_conversions)
  apply (rule IntArray2.full_to_undef_full)
  done

lemma proof_of_array2_ext_strategy19 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy19"
  apply (intro allI)
  apply (unfold DerivedNamesSig.derivable1_def)
  apply (intro allI impI)
  subgoal premises pre for j m i n p rows d st
  proof -
    have bounds: "0 \<le> i" "i < n" "0 \<le> j" "j < m"
      using pre unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have full: "st \<in> CharArray2.mixed_full p n m rows"
      using pre by (simp add: DerivedNamesSig.andp_def emp_left__char_mixed_reads)
    have len: "Zlength rows = n"
      using full CharArray2.mixed_full_Zlength[where x=p and n=n and m=m and rows=rows]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have roweq: "Znth i rows [] = Znth i rows d"
      by (rule Znth_indep) (use bounds len in auto)
    let ?row = "Znth i rows d"
    let ?base = "p + i*m"
    have outer: "st \<in> CharArray.mixed_full ?base m ?row **
        CharArray2.mixed_missing_i p i 0 n m rows"
      using full CharArray2.mixed_full_split_to_mixed_missing_i
        [OF bounds(1,2), where x=p and m=m and rows=rows]
      unfolding DerivedNamesSig.derivable1_def
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreCharAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_char roweq)
    obtain row_st outer_st where outer_parts:
      "FunAssertion.SL.join row_st outer_st st"
      "row_st \<in> CharArray.mixed_full ?base m ?row"
      "outer_st \<in> CharArray2.mixed_missing_i p i 0 n m rows"
      using outer unfolding DerivedNamesSig.sepcon_def by blast
    have inner: "row_st \<in> CharArray.mixedstoreA ?base j (Znth j ?row None) **
        CharArray.mixed_missing_i ?base j 0 m ?row"
      using outer_parts(2) CharArray.mixed_full_split_to_mixed_missing_i
        [OF bounds(3,4), where x="?base" and xs="?row" and d=None]
      unfolding DerivedNamesSig.derivable1_def by blast
    obtain cell_st inner_st where inner_parts:
      "FunAssertion.SL.join cell_st inner_st row_st"
      "cell_st \<in> CharArray.mixedstoreA ?base j (Znth j ?row None)"
      "inner_st \<in> CharArray.mixed_missing_i ?base j 0 m ?row"
      using inner unfolding DerivedNamesSig.sepcon_def by blast
    have guarded: "cell_st \<in> (ALL v::int.
        (TT && \<lceil>v = Array2.mixed_val ?row j\<rceil>\<^sub>p &&
          \<lceil>Array2.mixed_def ?row j\<rceil>\<^sub>p && emp) -*
        (TT && (emp ** poly_store FET_char (?base+j) v)))"
      using inner_parts(2)
      unfolding DerivedNamesSig.allp_def DerivedNamesSig.wand_def
        DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
        DerivedNamesSig.truep_def DerivedNamesSig.emp_def
      by (auto simp: emp_left__char_mixed_reads
        emp_left__char_mixed_reads[unfolded DerivedNamesSig.emp_def]
        Array2.mixed_def_def Array2.mixed_val_def
        CommonAssertion.DerivedPred_Operations_Internal.poly_store_def
        StoreCharAsElement_Internal.storeA_def c_layout_operations_Internal.sizeof_char
        split: option.splits if_splits dest: FunAssertion.SL.unit_spec)
    note assembled = reorder__char_mixed_reads
      [OF inner_parts(1) outer_parts(1) guarded inner_parts(3) outer_parts(3)]
    show ?thesis using assembled
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        emp_left__char_mixed_reads c_layout_operations_Internal.sizeof_char)
  qed
  done

lemma proof_of_array2_ext_strategy20 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy20"
  using proof_of_array2_ext_strategy19
  by (simp add: algebra_simps c_layout_operations_Internal.sizeof_char)

lemma proof_of_array2_ext_strategy21 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy21"
  using proof_of_array2_ext_strategy19
  unfolding
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_char split: if_splits)

lemma proof_of_array2_ext_strategy22 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy22"
  apply (intro allI)
  apply (unfold DerivedNamesSig.derivable1_def)
  apply (intro allI impI)
  subgoal premises pre for j m i n p rows d st
  proof -
    have bounds: "0 \<le> i" "i < n" "0 \<le> j" "j < m"
      using pre unfolding DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    have full: "st \<in> CharArray2.mixed_full p n m rows"
      using pre by (simp add: DerivedNamesSig.andp_def emp_left__char_mixed_reads)
    have len: "Zlength rows = n"
      using full CharArray2.mixed_full_Zlength[where x=p and n=n and m=m and rows=rows]
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast
    have roweq: "Znth i rows [] = Znth i rows d"
      by (rule Znth_indep) (use bounds len in auto)
    let ?row = "Znth i rows d"
    let ?base = "p + i*m"
    have outer: "st \<in> CharArray.mixed_full ?base m ?row **
        CharArray2.mixed_missing_i p i 0 n m rows"
      using full CharArray2.mixed_full_split_to_mixed_missing_i
        [OF bounds(1,2), where x=p and m=m and rows=rows]
      unfolding DerivedNamesSig.derivable1_def
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreCharAsElement_Internal.sizeA_def c_layout_operations_Internal.sizeof_char roweq)
    obtain row_st outer_st where outer_parts:
      "FunAssertion.SL.join row_st outer_st st"
      "row_st \<in> CharArray.mixed_full ?base m ?row"
      "outer_st \<in> CharArray2.mixed_missing_i p i 0 n m rows"
      using outer unfolding DerivedNamesSig.sepcon_def by blast
    have inner: "row_st \<in> CharArray.mixedstoreA ?base j (Znth j ?row None) **
        CharArray.mixed_missing_i ?base j 0 m ?row"
      using outer_parts(2) CharArray.mixed_full_split_to_mixed_missing_i
        [OF bounds(3,4), where x="?base" and xs="?row" and d=None]
      unfolding DerivedNamesSig.derivable1_def by blast
    obtain cell_st inner_st where inner_parts:
      "FunAssertion.SL.join cell_st inner_st row_st"
      "cell_st \<in> CharArray.mixedstoreA ?base j (Znth j ?row None)"
      "inner_st \<in> CharArray.mixed_missing_i ?base j 0 m ?row"
      using inner unfolding DerivedNamesSig.sepcon_def by blast
    have undef: "cell_st \<in> undef_store_char (?base+j)"
      using inner_parts(2) CharArray.mixedstoreA_to_undefstoreA
      unfolding DerivedNamesSig.derivable1_def StoreCharAsElement_Internal.undefstoreA_def
      by (simp add: c_layout_operations_Internal.sizeof_char)
    have guarded: "cell_st \<in> (TT && emp) -*
        (TT && (emp ** poly_undef_store FET_char (?base+j)))"
      using undef
      unfolding DerivedNamesSig.wand_def DerivedNamesSig.andp_def
        DerivedNamesSig.truep_def DerivedNamesSig.emp_def
      by (auto simp: emp_left__char_mixed_reads
        emp_left__char_mixed_reads[unfolded DerivedNamesSig.emp_def]
        CommonAssertion.SimpleC_Arch_Operations.poly_undef_store_def
        StoreCharAsElement_Internal.undefstoreA_def c_layout_operations_Internal.sizeof_char
        dest: FunAssertion.SL.unit_spec)
    note assembled = reorder__char_mixed_reads
      [OF inner_parts(1) outer_parts(1) guarded inner_parts(3) outer_parts(3)]
    show ?thesis using assembled
      by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
        emp_left__char_mixed_reads c_layout_operations_Internal.sizeof_char)
  qed
  done

lemma proof_of_array2_ext_strategy23 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy23"
  using proof_of_array2_ext_strategy22
  by (simp add: algebra_simps c_layout_operations_Internal.sizeof_char)

lemma proof_of_array2_ext_strategy24 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy24"
  using proof_of_array2_ext_strategy22
  unfolding
    DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
  by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_char split: if_splits)

lemma proof_of_array2_ext_strategy31 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy31"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions)
  apply (rule guarded_conversion__array_conversions)
  apply (rule Array2Convert.char_mixed_full_to_full)
  done

lemma proof_of_array2_ext_strategy32 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy32"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions
      wand_emp__array_conversions)
  apply (rule CharArray2.mixed_full_to_undef_full)
  done

lemma proof_of_array2_ext_strategy33 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy33"
  apply (intro allI)
  apply (simp only: true_and__array_conversions emp_left__array_conversions
      wand_emp__array_conversions)
  apply (rule CharArray2.full_to_undef_full)
  done

lemma proof_of_array2_ext_strategy7 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy7"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    have step:
      "(emp ** IntArray2.mixed_missing_i sp si 0 sn sm srows **
         IntArray.mixed_full (sp + si * sm * 4) sm srow) |--
        ((emp ** IntArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.IntArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_int algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy8 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy8"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for sw sm sn si srows sp srow
  proof -
    have step:
      "(emp ** IntArray2.mixed_missing_i sp si 0 sn sm srows **
         IntArray.mixed_full (sp + si * sm * 4) sm srow) |--
        ((emp ** IntArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.IntArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_int algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy9 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy9"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    have step:
      "(emp ** IntArray2.mixed_missing_i sp si 0 sn sm srows **
         IntArray.mixed_full (sp + si * sm * 4) sm srow) |--
        ((emp ** IntArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.IntArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreIntAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_int algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy25 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy25"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    have step:
      "(emp ** CharArray2.mixed_missing_i sp si 0 sn sm srows **
         CharArray.mixed_full (sp + si * sm * 1) sm srow) |--
        ((emp ** CharArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.CharArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreCharAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_char algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy26 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy26"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for sw sm sn si srows sp srow
  proof -
    have step:
      "(emp ** CharArray2.mixed_missing_i sp si 0 sn sm srows **
         CharArray.mixed_full (sp + si * sm * 1) sm srow) |--
        ((emp ** CharArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.CharArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreCharAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_char algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy27 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy27"
  proof -
  show ?thesis
  apply (intro allI)
  subgoal for si sn srows sm sp srow
  proof -
    have step:
      "(emp ** CharArray2.mixed_missing_i sp si 0 sn sm srows **
         CharArray.mixed_full (sp + si * sm * 1) sm srow) |--
        ((emp ** CharArray2.mixed_full sp sn sm (Array2.replace_mixed_row si srow srows)) **
          (emp -* emp))"
      if B: "0 \<le> si" "si < sn"
      unfolding Array2.replace_mixed_row_def
      apply (rule merge_wrap__mixed_row_merges)
      using rules.CharArray2.mixed_missing_i_merge_to_mixed_full[OF B,
        where x=sp and m=sm and row=srow and rows=srows]
      by (simp add: Array2Lib_Operations_Internal.row_addr_def
        StoreCharAsElement_Internal.sizeA_def
        c_layout_operations_Internal.sizeof_char algebra_simps)
    show ?thesis
      using step
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
        DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
      by (auto simp: algebra_simps c_layout_operations_Internal.sizeof_int
        c_layout_operations_Internal.sizeof_char split: if_splits)
  qed
  done
qed

lemma proof_of_array2_ext_strategy10 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy10"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sj sm si sn sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> IntArray2.undef_full sp sn sm"
        
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "IntArray.undef_full (sp + (si * sm) * 4) sm"
      let ?M = "IntArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_int (sp + (si * sm) * 4 + sj * 4)"
      have split: "IntArray2.undef_full sp sn sm |-- ?R ** ?M"
        using IntArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreIntAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out 
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy11 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy11"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sj sm si sn sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> IntArray2.undef_full sp sn sm"
        
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "IntArray.undef_full (sp + (si * sm) * 4) sm"
      let ?M = "IntArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_int (sp + (si * sm) * 4 + sj * 4)"
      have split: "IntArray2.undef_full sp sn sm |-- ?R ** ?M"
        using IntArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreIntAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out 
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy12 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy12"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sw sm sn si sj sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> IntArray2.undef_full sp sn sm"
        and width: "sw = sm"
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "IntArray.undef_full (sp + (si * sm) * 4) sm"
      let ?M = "IntArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_int (sp + (si * sm) * 4 + sj * 4)"
      have split: "IntArray2.undef_full sp sn sm |-- ?R ** ?M"
        using IntArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreIntAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out width
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_int algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy28 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy28"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sj sm si sn sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> CharArray2.undef_full sp sn sm"
        
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "CharArray.undef_full (sp + (si * sm) * 1) sm"
      let ?M = "CharArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_char (sp + (si * sm) * 1 + sj * 1)"
      have split: "CharArray2.undef_full sp sn sm |-- ?R ** ?M"
        using CharArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreCharAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out 
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy29 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy29"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sj sm si sn sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> CharArray2.undef_full sp sn sm"
        
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "CharArray.undef_full (sp + (si * sm) * 1) sm"
      let ?M = "CharArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_char (sp + (si * sm) * 1 + sj * 1)"
      have split: "CharArray2.undef_full sp sn sm |-- ?R ** ?M"
        using CharArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreCharAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out 
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy30 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy30"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises pre for sw sm sn si sj sp h
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        and p: "h \<in> CharArray2.undef_full sp sn sm"
        and width: "sw = sm"
        using pre
        by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
            DerivedNamesSig.truep_def emp_sep__undef_row_splits split: if_splits)
      let ?R = "CharArray.undef_full (sp + (si * sm) * 1) sm"
      let ?M = "CharArray2.undef_missing_i sp si 0 sn sm"
      let ?A = "poly_undef_store FET_char (sp + (si * sm) * 1 + sj * 1)"
      have split: "CharArray2.undef_full sp sn sm |-- ?R ** ?M"
        using CharArray2.undef_full_split_to_undef_missing_i[OF lo hi, where x=sp and m=sm]
        by (simp add: Array2Lib_Operations_Internal.row_addr_def
            StoreCharAsElement_Internal.sizeA_def CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
      have row: "h \<in> ?R ** ?M"
        using split p unfolding DerivedNamesSig.derivable1_def by blast
      have swapped: "h \<in> ?M ** ?R"
        using row FunAssertion.SL.join_comm
        unfolding DerivedNamesSig.sepcon_def by blast
      have out: "h \<in> (?M ** ?R) ** (?A -* ?A)"
        by (rule subsetD[OF identity_frame__undef_row_splits swapped])
      show ?thesis
        using out width
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
            emp_sep__undef_row_splits CNotation.c_layout_operations_Internal.sizeof_char algebra_simps)
    qed
    done
qed

lemma proof_of_array2_ext_strategy16 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy16"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for si sn srows sm sp srow st
    proof -
      have lo: "0 \<le> si" and hi: "si < sn"
        using H by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def split: if_splits)
      have source: "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (CharArray2.missing_i sp si 0 sn sm srows)
          (CharArray.full (sp + si * sm) sm srow)"
        using H by (auto simp: DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
          DerivedNamesSig.truep_def emp_left__char_row_merges
          CNotation.c_layout_operations_Internal.sizeof_char split: if_splits)
      have step: "DerivedNamesSig.sepcon FunAssertion.SL.join
          (CharArray.full (sp + si * sm) sm srow)
          (CharArray2.missing_i sp si 0 sn sm srows) \<subseteq>
          CharArray2.full sp sn sm (replace_Znth si srow srows)"
        using CharArray2.missing_i_merge_to_full[OF lo hi, where x=sp and m=sm and row=srow and rows=srows]
        unfolding DerivedNamesSig.derivable1_def Array2Lib_Operations_Internal.row_addr_def
          StoreCharAsElement_Internal.sizeA_def
        by (simp add: subset_iff CNotation.c_layout_operations_Internal.sizeof_char)
      obtain a b where ab: "FunAssertion.SL.join a b st"
        and a: "a \<in> CharArray2.missing_i sp si 0 sn sm srows"
        and b: "b \<in> CharArray.full (sp + si * sm) sm srow"
        using source unfolding DerivedNamesSig.sepcon_def by auto
      have swapped: "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (CharArray.full (sp + si * sm) sm srow)
          (CharArray2.missing_i sp si 0 sn sm srows)"
        using a b FunAssertion.SL.join_comm[OF ab]
        unfolding DerivedNamesSig.sepcon_def by auto
      have q: "st \<in> CharArray2.full sp sn sm (replace_Znth si srow srows)"
        by (rule subsetD[OF step swapped])
      have out: "st \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
          (CharArray2.full sp sn sm (replace_Znth si srow srows))
          (DerivedNamesSig.wand FunAssertion.SL.join
            (DerivedNamesSig.emp FunAssertion.SL.is_unit)
            (DerivedNamesSig.emp FunAssertion.SL.is_unit))"
        by (rule subsetD[OF add_empty_wand__char_row_merges q])
      show ?thesis using out
        by (simp add: DerivedNamesSig.andp_def DerivedNamesSig.truep_def
          emp_left__char_row_merges Array2.replace_row_def)
    qed
    done
qed

lemma proof_of_array2_ext_strategy17 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy17"
  proof -
  show ?thesis
    unfolding DerivedNamesSig.derivable1_def
    apply (intro allI impI)
    subgoal premises H for sw sm sn si srows sp srow st
    proof -
      note R = proof_of_array2_ext_strategy16[
        THEN spec[where x=si], THEN spec[where x=sn], THEN spec[where x=srows],
        THEN spec[where x=sm], THEN spec[where x=sp], THEN spec[where x=srow]]
      show ?thesis using R H
        unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
        by (auto simp: CNotation.c_layout_operations_Internal.sizeof_char algebra_simps split: if_splits)
    qed
    done
qed

lemma proof_of_array2_ext_strategy18 [array2_ext_strategy_goal_vc_proofs, qcp_strategy_proofs]: "vc.array2_ext_strategy18"
  by (rule proof_of_array2_ext_strategy16)

end

end
