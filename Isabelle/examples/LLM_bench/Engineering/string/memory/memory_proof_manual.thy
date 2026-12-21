theory memory_proof_manual
  imports memory_goal memory_proof_auto "Strategy_string.string_strategy_proof"

  memory_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: memory_goal.memory_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

lemma selected_size_char:
  "sizeof_for_arch CArch.Arch32.ptr_size memory_c_program.ProgramCEnv FET_char = 1"
  by (simp add: scalar_sizes_for_arch CArch.Arch32.ptr_size_def)

lemma proof_of_memcpy_entail_wit_1_split_goal_1: "vc.memcpy_entail_wit_1_split_goal_1"
  by (simp add: Positional.sublist_def)

lemma proof_of_memcpy_entail_wit_2_split_goal_1: "vc.memcpy_entail_wit_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for bytes n i
  proof -
    have bound: "i < Zlength bytes" using h by simp
    show ?thesis using Stdlib_StringLib.helper_sublist_snoc_Z[OF h(6) bound, of 0]
      by simp
  qed
  done

lemma proof_of_memcpy_return_wit_1_split_goal_spatial: "vc.memcpy_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs dest n i
  proof -
    have eq: "i = n" using h by linarith
    have sl: "Positional.sublist 0 n xs = xs" using h by (simp add: sublist_self)
    show ?thesis by (simp only: eq sl DerivedNamesSig.derivable1_def HOL.simp_thms)
  qed
  done

lemma proof_of_memmove_entail_wit_1_1_split_goal_spatial: "vc.memmove_entail_wit_1_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for memory base source destination mode dest0 src0 n0 dest_pre src_pre n_pre
  proof -
    have z: "Stdlib_StringLib.memmove_content memory source destination 0 = memory"
      by (rule Stdlib_StringLib.memmove_content_zero; intro conjI; use h in linarith)
    show ?thesis
      using rules.char_buffer_seg_view[where base=base and offset=source and extent="Zlength memory" and contents=memory] h(3,13)
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by (simp only: z; blast 6)
  qed
  done

lemma proof_of_memmove_entail_wit_1_2_split_goal_1: "vc.memmove_entail_wit_1_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (simp add: Positional.sublist_def)

lemma proof_of_memmove_entail_wit_1_2_split_goal_spatial: "vc.memmove_entail_wit_1_2_split_goal_spatial"
  unfolding DerivedNamesSig.derivable1_def
  by (simp add: ArrayLib_Operations_Internal.undef_full_def ArrayLib_Operations_Internal.undef_seg_def store_undef_array_def)

lemma proof_of_memmove_entail_wit_2_1_split_goal_1: "vc.memmove_entail_wit_2_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 base source destination mode dest0 src0 n0 idx0
  proof -
    have read0: "Znth (source+idx0) (Stdlib_StringLib.memmove_content xs0 source destination idx0) 0 = Znth (source+idx0) xs0 0"
      by (rule Stdlib_StringLib.memmove_content_outside) (use h in \<open>linarith+\<close>)
    show ?thesis using read0 by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def algebra_simps)
  qed
  done

lemma proof_of_memmove_entail_wit_2_1_split_goal_spatial: "vc.memmove_entail_wit_2_1_split_goal_spatial"
  by (intro allI impI; simp add: rules.char_buffer_seg_view[THEN assertion_eq__forward] DerivedNamesSig.derivable1_def)

lemma proof_of_memmove_entail_wit_3_1_split_goal_spatial: "vc.memmove_entail_wit_3_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs0 base source destination mode dest0 src0 n0 idx0 val0
  proof -
    have cast0: "IntLib.signed_last_nbits (Znth (source+idx0) xs0 0) 8 = Znth (source+idx0) xs0 0"
      by (rule Stdlib_StringLib.ascii_Znth_cast) (use h in \<open>assumption | linarith\<close>)+
    have read0: "Znth (source+idx0) (Stdlib_StringLib.memmove_content xs0 source destination idx0) 0 = Znth (source+idx0) xs0 0"
      by (rule Stdlib_StringLib.memmove_content_outside) (use h in \<open>linarith+\<close>)
    have step0: "replace_Znth (destination+idx0) (Znth (source+idx0) (Stdlib_StringLib.memmove_content xs0 source destination idx0) 0) (Stdlib_StringLib.memmove_content xs0 source destination idx0) = Stdlib_StringLib.memmove_content xs0 source destination (idx0+1)"
      by (rule Stdlib_StringLib.memmove_content_forward_step) (use h in \<open>linarith+\<close>)
    show ?thesis using h cast0 step0 read0
      by (simp add: rules.char_buffer_seg_view[THEN assertion_eq__forward] DerivedNamesSig.derivable1_def algebra_simps)
  qed
  done

lemma proof_of_memmove_entail_wit_3_2_split_goal_1: "vc.memmove_entail_wit_3_2_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for bytes mode n i v
  proof -
    have bound: "i < Zlength bytes" using h by simp
    have cast: "IntLib.signed_last_nbits (Znth i bytes 0) 8 = Znth i bytes 0"
      by (rule Stdlib_StringLib.ascii_Znth_cast[OF h(6) h(3) bound])
    show ?thesis using Stdlib_StringLib.helper_sublist_snoc_Z[OF h(3) bound, of 0]
      by (simp only: h(8) cast)
  qed
  done

lemma proof_of_memmove_entail_wit_4_1_split_goal_spatial: "vc.memmove_entail_wit_4_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for memory base source destination mode dest0 src0 n0 dest_pre src_pre n_pre
  proof -
    have b1: "0 \<le> source+n_pre \<and> source+n_pre \<le> Zlength memory"
      using h by (intro conjI; linarith)
    have b2: "0 \<le> destination+n_pre \<and> destination+n_pre \<le> Zlength memory"
      using h by (intro conjI; linarith)
    have z: "Stdlib_StringLib.memmove_content memory (source+n_pre) (destination+n_pre) (n0-n_pre) = memory"
      using Stdlib_StringLib.memmove_content_zero[OF b1 b2] h(4) by simp
    show ?thesis
      using rules.char_buffer_seg_view[where base=base and offset=source and extent="Zlength memory" and contents=memory] h(3,13)
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by (simp only: z; blast 6)
  qed
  done

lemma proof_of_memmove_entail_wit_4_2_split_goal_1: "vc.memmove_entail_wit_4_2_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (simp add: Positional.sublist_def)

lemma proof_of_memmove_entail_wit_4_2_split_goal_spatial: "vc.memmove_entail_wit_4_2_split_goal_spatial"
  unfolding DerivedNamesSig.derivable1_def
    ArrayLib_Operations_Internal.undef_full_def ArrayLib_Operations_Internal.undef_seg_def store_undef_array_def
  by simp

lemma proof_of_memmove_entail_wit_5_1_split_goal_1: "vc.memmove_entail_wit_5_1_split_goal_1"
  apply (intro allI impI)
  subgoal premises h for xs0 base source destination mode dest0 src0 n0 idx0
  proof -
    have read0: "Znth (source+(idx0-1)) (Stdlib_StringLib.memmove_content xs0 (source+idx0) (destination+idx0) (n0-idx0)) 0 = Znth (source+(idx0-1)) xs0 0"
      by (rule Stdlib_StringLib.memmove_content_outside) (use h in \<open>linarith+\<close>)
    show ?thesis using read0 by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def algebra_simps)
  qed
  done

lemma proof_of_memmove_entail_wit_5_1_split_goal_spatial: "vc.memmove_entail_wit_5_1_split_goal_spatial"
  by (intro allI impI; simp add: rules.char_buffer_seg_view[THEN assertion_eq__backward_fill] DerivedNamesSig.derivable1_def)

lemma proof_of_memmove_entail_wit_5_2_split_goal_spatial: "vc.memmove_entail_wit_5_2_split_goal_spatial"
  unfolding selected_size_char
  by (simp add: DerivedNamesSig.derivable1_def)

lemma proof_of_memmove_entail_wit_6_1_split_goal_spatial: "vc.memmove_entail_wit_6_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs0 base source destination mode dest0 src0 n0 idx0 val0
  proof -
    have cast0: "IntLib.signed_last_nbits (Znth (source+idx0) xs0 0) 8 = Znth (source+idx0) xs0 0"
      by (rule Stdlib_StringLib.ascii_Znth_cast) (use h in \<open>assumption | linarith\<close>)+
    have read0: "Znth (source+idx0) (Stdlib_StringLib.memmove_content xs0 (source+(idx0+1)) (destination+(idx0+1)) (n0-(idx0+1))) 0 = Znth (source+idx0) xs0 0"
      by (rule Stdlib_StringLib.memmove_content_outside) (use h in \<open>linarith+\<close>)
    have step0: "replace_Znth (destination+idx0) (Znth (source+idx0) (Stdlib_StringLib.memmove_content xs0 (source+(idx0+1)) (destination+(idx0+1)) (n0-(idx0+1))) 0) (Stdlib_StringLib.memmove_content xs0 (source+(idx0+1)) (destination+(idx0+1)) (n0-(idx0+1))) = Stdlib_StringLib.memmove_content xs0 (source+idx0) (destination+idx0) (n0-idx0)"
      using Stdlib_StringLib.memmove_content_backward_step[where source=source and destination=destination and i="idx0+1" and nbytes=n0 and xs=xs0] h by simp
    show ?thesis using h cast0 step0 read0
      by (simp add: rules.char_buffer_seg_view[THEN assertion_eq__backward_fill] DerivedNamesSig.derivable1_def algebra_simps)
  qed
  done

lemma proof_of_memmove_entail_wit_6_2_split_goal_spatial: "vc.memmove_entail_wit_6_2_split_goal_spatial"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for bytes mode dest0 n0 i v
  proof -
    have ib: "i < Zlength bytes" using h by simp
    have cast: "IntLib.signed_last_nbits v 8 = Znth i bytes 0"
      using Stdlib_StringLib.ascii_Znth_cast[OF h(6,3) ib] h(8) by simp
    have mid: "i+1 <= n0" using h by linarith
    have xs: "Positional.sublist i n0 bytes = Znth i bytes 0 # Positional.sublist (i+1) n0 bytes"
      using Length.sublist_split[where xs=bytes and lo=i and mid="i+1" and hi=n0, OF h(3) _ mid]
        Length.sublist_single[OF h(3) ib, where d="0::int"] h(7)
      by simp
    have tail: "CharArray.seg (dest0+i) 1 (n0-i) (Positional.sublist (i+1) n0 bytes) =
        CharArray.full (dest0+(i+1)) (n0-(i+1)) (Positional.sublist (i+1) n0 bytes)"
      using CharArray.seg_0_shift[where x="dest0+i" and lo=1 and hi="n0-i" and xs="Positional.sublist (i+1) n0 bytes"]
      unfolding DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
        ArrayLib_Operations_Internal.full_def ArrayLib_Operations_Internal.seg_def store_array_def
      by (auto simp: StoreCharAsElement_Internal.sizeA_def mult_1_right algebra_simps)
    have whole: "CharArray.full (dest0+i) (n0-i) (Positional.sublist i n0 bytes) =
        DerivedNamesSig.sepcon FunAssertion.SL.join (store_char (dest0+i) (Znth i bytes 0))
          (CharArray.full (dest0+(i+1)) (n0-(i+1)) (Positional.sublist (i+1) n0 bytes))"
      using CharArray.full_unfold[where x="dest0+i" and n="n0-i" and a="Znth i bytes 0" and xs="Positional.sublist (i+1) n0 bytes"]
      unfolding xs tail DerivedNamesSig.logic_equiv_def DerivedNamesSig.derivable1_def
      by (auto simp: StoreCharAsElement_Internal.cell_def StoreCharAsElement_Internal.sizeA_def)
    show ?thesis
      by (simp add: cast whole mult_1_right DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_memmove_return_wit_1_split_goal_spatial: "vc.memmove_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs base source destination mode dest src n i
  proof -
    have eq: "i = n" using h by linarith
    have addr: "src = base + source" using h by simp
    note view = rules.char_buffer_seg_view[of base source "Zlength xs" "Stdlib_StringLib.memmove_content xs source destination n"]
    show ?thesis using view
      by (simp add: eq addr DerivedNamesSig.logic_equiv_def)
  qed
  done

lemma proof_of_memmove_return_wit_2_split_goal_spatial: "vc.memmove_return_wit_2_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs mode dest n i
  proof -
    have eq: "i = n" using h by linarith
    have sl: "Positional.sublist 0 n xs = xs" using h by (simp add: sublist_self)
    show ?thesis by (simp only: eq sl DerivedNamesSig.derivable1_def HOL.simp_thms)
  qed
  done

lemma proof_of_memmove_return_wit_3_split_goal_spatial: "vc.memmove_return_wit_3_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for xs base source destination mode dest src n i
  proof -
    have eq: "i = 0" using h by linarith
    have addr: "src = base + source" using h by simp
    note view = rules.char_buffer_seg_view[of base source "Zlength xs" "Stdlib_StringLib.memmove_content xs source destination n"]
    show ?thesis using view
      by (simp add: eq addr DerivedNamesSig.logic_equiv_def)
  qed
  done

lemma proof_of_memmove_return_wit_4_split_goal_spatial: "vc.memmove_return_wit_4_split_goal_spatial"
  unfolding selected_size_char
  apply (intro allI impI)
  subgoal premises h for xs mode dest n i
  proof -
    have eq: "i = 0" using h by linarith
    have sl: "Positional.sublist 0 n xs = xs" using h by (simp add: sublist_self)
    show ?thesis by (simp add: eq sl DerivedNamesSig.derivable1_def)
  qed
  done

lemma proof_of_memset_entail_wit_1_split_goal_1: "vc.memset_entail_wit_1_split_goal_1"
  by (simp add: ArrayLibCore.repeat_Z_def)

lemma proof_of_memset_entail_wit_2_split_goal_1: "vc.memset_entail_wit_2_split_goal_1"
  by (intro allI impI; simp add: ArrayLibCore.repeat_Z_tail)

lemma proof_of_memset_return_wit_1_split_goal_spatial: "vc.memset_return_wit_1_split_goal_spatial"
  apply (intro allI impI)
  subgoal premises h for s c n i
  proof -
    have eq: "i = n" using h by linarith
    show ?thesis
      by (simp only: eq DerivedNamesSig.derivable1_def; intro allI impI; assumption)
  qed
  done

lemma proof_of_memcpy_entail_wit_1 [memory_goal_vc_proofs]: "vc.memcpy_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes n
    using proof_of_memcpy_entail_wit_1_split_goal_1[rule_format, OF h]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_memcpy_entail_wit_2 [memory_goal_vc_proofs]: "vc.memcpy_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes n i
    using proof_of_memcpy_entail_wit_2_split_goal_1[rule_format, OF h]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_memcpy_return_wit_1 [memory_goal_vc_proofs]: "vc.memcpy_return_wit_1"
  by (rule disjI2, rule proof_of_memcpy_return_wit_1_split_goal_spatial)

lemma proof_of_memmove_entail_wit_1_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_1_1"
  by (rule disjI2; rule proof_of_memmove_entail_wit_1_1_split_goal_spatial)

lemma proof_of_memmove_entail_wit_1_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_1_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for xs md d s n dp sp np
  proof -
    note p = proof_of_memmove_entail_wit_1_2_split_goal_1
      [rule_format, OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9)]
    note q = proof_of_memmove_entail_wit_1_2_split_goal_spatial
      [rule_format, OF h(1) h(2) h(3) h(4) h(5) h(6) h(7) h(8) h(9)]
    show ?thesis using p q
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_memmove_entail_wit_2_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_2_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note parts = proof_of_memmove_entail_wit_2_1_split_goal_1[rule_format, OF h] proof_of_memmove_entail_wit_2_1_split_goal_spatial[rule_format, OF h]
    show ?thesis using parts
      by (auto simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_memmove_entail_wit_3_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_3_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note parts = proof_of_memmove_entail_wit_3_1_split_goal_spatial[rule_format, OF h]
    show ?thesis using parts
      by (auto simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_memmove_entail_wit_3_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_3_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for bytes mode n i v
    using proof_of_memmove_entail_wit_3_2_split_goal_1[rule_format, OF h]
    by (simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  done

lemma proof_of_memmove_entail_wit_4_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_4_1"
  by (rule disjI2; rule proof_of_memmove_entail_wit_4_1_split_goal_spatial)

lemma proof_of_memmove_entail_wit_4_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_4_2"
  unfolding selected_size_char
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note p = proof_of_memmove_entail_wit_4_2_split_goal_1[rule_format, OF h]
    note q = proof_of_memmove_entail_wit_4_2_split_goal_spatial[rule_format, OF h]
    show ?thesis using p q
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
      by auto
  qed
  done

lemma proof_of_memmove_entail_wit_5_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_5_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h
  proof -
    note parts = proof_of_memmove_entail_wit_5_1_split_goal_1[rule_format, OF h] proof_of_memmove_entail_wit_5_1_split_goal_spatial[rule_format, OF h]
    show ?thesis using parts
      by (auto simp add: DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def)
  qed
  done

lemma proof_of_memmove_entail_wit_5_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_5_2"
  unfolding selected_size_char
  by (rule disjI2; rule proof_of_memmove_entail_wit_5_2_split_goal_spatial[unfolded selected_size_char])

lemma proof_of_memmove_entail_wit_6_1 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_6_1"
  by (rule disjI2; rule proof_of_memmove_entail_wit_6_1_split_goal_spatial)

lemma proof_of_memmove_entail_wit_6_2 [memory_goal_vc_proofs]: "vc.memmove_entail_wit_6_2"
  unfolding selected_size_char
  by (rule disjI2; rule proof_of_memmove_entail_wit_6_2_split_goal_spatial[unfolded selected_size_char])

lemma proof_of_memmove_return_wit_1 [memory_goal_vc_proofs]: "vc.memmove_return_wit_1"
  by (rule disjI2, rule proof_of_memmove_return_wit_1_split_goal_spatial)

lemma proof_of_memmove_return_wit_2 [memory_goal_vc_proofs]: "vc.memmove_return_wit_2"
  by (rule disjI2, rule proof_of_memmove_return_wit_2_split_goal_spatial)

lemma proof_of_memmove_return_wit_3 [memory_goal_vc_proofs]: "vc.memmove_return_wit_3"
  by (rule disjI2; rule proof_of_memmove_return_wit_3_split_goal_spatial)

lemma proof_of_memmove_return_wit_4 [memory_goal_vc_proofs]: "vc.memmove_return_wit_4"
  unfolding selected_size_char
  by (rule disjI2; rule proof_of_memmove_return_wit_4_split_goal_spatial[unfolded selected_size_char])

lemma proof_of_memset_entail_wit_1 [memory_goal_vc_proofs]: "vc.memset_entail_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for c n
  proof -
    note eq = proof_of_memset_entail_wit_1_split_goal_1[rule_format, OF h]
    show ?thesis
      by (simp only: eq DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def mem_Collect_eq UNIV_I HOL.simp_thms;
          intro allI impI; assumption)
  qed
  done

lemma proof_of_memset_entail_wit_2 [memory_goal_vc_proofs]: "vc.memset_entail_wit_2"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises h for c n i
  proof -
    note eq = proof_of_memset_entail_wit_2_split_goal_1[rule_format, OF h]
    show ?thesis
      by (simp only: eq DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
          DerivedNamesSig.truep_def DerivedNamesSig.coq_prop_def mem_Collect_eq UNIV_I HOL.simp_thms;
          intro allI impI; assumption)
  qed
  done

lemma proof_of_memset_return_wit_1 [memory_goal_vc_proofs]: "vc.memset_return_wit_1"
  by (rule disjI2; rule proof_of_memset_return_wit_1_split_goal_spatial)

end

end
