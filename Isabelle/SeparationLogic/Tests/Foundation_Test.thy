theory Foundation_Test
  imports SimpleC_SL.Zbits SimpleC_SL.ListLib
    SimpleC_SL.SetsDomain SimpleC_SL.relations SimpleC_SL.IntLib
    SimpleC_SL.CArch SimpleC_SL.VMap SimpleC_SL.BinaryTree Unifysl.PTree
begin

lemma zquot_examples:
  "zquot 7 3 = 2 \<and> zquot (-7) 3 = -2 \<and> zquot 7 (-3) = -2 \<and> zquot 7 0 = 0"
  by (simp add: zquot_def signed_divide_int_def)

lemma zrem_examples:
  "zrem 7 3 = 1 \<and> zrem (-7) 3 = -1 \<and> zrem 7 0 = 7"
  by (simp add: zrem_def signed_modulo_int_def)

lemma word_repr_and_signed_boundaries:
  "Int.unsigned (Int.repr (-1)) = 4294967295 \<and>
   Int.signed (Int.repr 2147483648) = -2147483648 \<and>
   Byte.unsigned (Byte.repr 256) = 0 \<and>
   Int64.unsigned (Int64.repr (-1)) = 18446744073709551615"
  by (simp add: Int.unsigned_repr_eq Int.signed_repr_eq
      Byte.unsigned_repr_eq Int64.unsigned_repr_eq
      Int.modulus_def Int.half_modulus_def Byte.modulus_def
      Int64.modulus_def)

lemma word_signed_division_keeps_compcert_direction:
  "Int.signed (Int.divs (Int.repr (-7)) (Int.repr 3)) = -2 \<and>
   Int.signed (Int.mods (Int.repr (-7)) (Int.repr 3)) = -1"
  by (simp add: Int.divs_def Int.mods_def Int.signed_repr_eq
      Int.modulus_def Int.half_modulus_def zquot_def signed_divide_int_def zrem_as_difference)

lemma word_shift_and_rotate_examples:
  "Int.unsigned (Int.shl (Int.repr 1) (Int.repr 31)) = 2147483648 \<and>
   Int.unsigned (Int.shru (Int.repr 2147483648) (Int.repr 31)) = 1 \<and>
   Int.unsigned (Int.rol (Int.repr 1) (Int.repr 1)) = 2"
  by (simp add: Int.shl_def Int.shru_def Int.rol_def Int.unsigned_repr_eq
      Int.modulus_def Int.zwordsize_def)

lemma word_zero_divisor_and_oversized_shift_examples:
  "Int.unsigned (Int.divs (Int.repr 7) Int.zero) = 0 \<and>
   Int.signed (Int.mods (Int.repr (-7)) Int.zero) = -7 \<and>
   Int.unsigned (Int.shl Int.one (Int.repr 32)) = 0 \<and>
   Int.unsigned (Int.shru (Int.repr 7) (Int.repr 32)) = 0"
  by (simp add: Int.divs_def Int.mods_def Int.shl_def Int.shru_def
      Int.unsigned_repr_eq Int.signed_repr_eq Int.modulus_def
      Int.half_modulus_def zquot_def signed_divide_int_def zrem_as_difference Int.zero_def Int.one_def)

lemma word_high_multiply_examples:
  "Int.unsigned (Int.mulhu (Int.repr 65536) (Int.repr 65536)) = 1 \<and>
   Int.unsigned (Int.mulhs (Int.repr (-1)) (Int.repr (-1))) = 0"
  by (simp add: Int.mulhu_def Int.mulhs_def Int.one_bits_def
      Int.unsigned_repr_eq Int.signed_repr_eq Int.modulus_def
      Int.half_modulus_def)

lemma word_one_bits_reconstructs_the_value:
  "Int.int_of_one_bits (Int.one_bits (Int.repr 5)) = Int.repr 5"
  using Int.one_bits_decomp[of "Int.repr 5"] by simp

lemma word_one_bits_positions_are_in_range:
  "\<forall>i \<in> set (Int.one_bits (Int.repr 5)). Int.ltu i Int.iwordsize"
  by (blast intro: Int.one_bits_range)

lemma positive_is_shared_across_modules:
  fixes p :: num
  shows "(p :: PTree.positive) = (p :: Idents.var) \<and>
    (p :: Idents.var) = (p :: CompCert_Coqlib.positive)"
  by simp

lemma vmap_duplicate_keys_keep_the_first_source_value:
  fixes x :: Idents.var
  shows "vmap_update_list (\<lambda>_. (0::int)) [x, x] [1, 2] x = 1"
  by (simp add: vmap_update_def)

lemma binary_tree_elements_use_root_left_right_preorder:
  "BinaryTree.elements
      (BinaryTree.make_tree (1::int)
        (BinaryTree.make_tree 2 BinaryTree.empty BinaryTree.empty)
        (BinaryTree.make_tree 3 BinaryTree.empty BinaryTree.empty))
    = [1, 2, 3]"
  by simp

lemma vector_guard_examples:
  "vector_wf 2 [a,b] \<and> \<not> vector_wf 3 [a,b]"
  by (simp add: vector_wf_def)

lemma remove_eqdec_removes_every_matching_element:
  "remove_eqdec (1::int) [1, 2, 1, 1, 3] = [2, 3]"
  by simp

lemma list_prod_merge_requires_equal_lengths:
  "list_prod_merge [a, b] [x, y] = Some [(a, x), (b, y)] \<and>
   list_prod_merge [a] [x, y] = None \<and>
   list_prod_merge [a, b] [x] = None"
  by simp

lemma prop_general_union_observes_member_truth:
  "\<not> prop_general_union (\<lambda>b. b = False) \<and>
   prop_general_union (\<lambda>b. b = True)"
  by (auto simp: prop_general_union_def)

lemma prop_general_intersect_is_guarded:
  "prop_general_intersect (\<lambda>b. b = True) \<and>
   prop_general_intersect (\<lambda>_. False)"
  by (auto simp: prop_general_intersect_def)

lemma mono_rel_keeps_distinct_source_and_target_types:
  "mono_rel ((\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool)
    ((\<le>) :: int \<Rightarrow> int \<Rightarrow> bool) (\<lambda>n. int n)"
  by (auto simp: mono_rel_def)

lemma compose_mono_rel_keeps_the_intermediate_type:
  assumes
    "mono_rel leA leB (f :: 'a \<Rightarrow> 'b)"
    "mono_rel leB leC (g :: 'b \<Rightarrow> 'c)"
  shows "mono_rel leA leC (g \<circ> f)"
  using assms by (rule compose_mono_rel)

lemma continuous_rel_allows_distinct_source_and_target_types:
  "continuous_rel ((\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool)
    ((=) :: int \<Rightarrow> int \<Rightarrow> bool)
    (\<lambda>_ :: nat \<Rightarrow> nat. 0)
    (\<lambda>_ :: nat \<Rightarrow> int. 0)
    (\<lambda>_ :: nat. 0)"
  by (simp add: continuous_rel_def)

lemma byte_cast_names_keep_the_rocq_direction:
  "byte_eqm x (unsigned_last_nbits x 8) \<and>
   byte_eqm x (signed_last_nbits x 8)"
  using Byte_cast_correct UByte_cast_correct by blast

lemma int_cast_correct_keeps_the_concrete_cast_result:
  assumes "Int.min_signed \<le> x" "x \<le> Int.max_signed"
  shows "Int.cast_unsigned x = unsigned_last_nbits x 32"
  by (rule Int_cast_correct[OF assms])

lemma uint64_cast_correct_keeps_the_concrete_cast_result:
  assumes "0 \<le> x" "x \<le> Int64.max_unsigned"
  shows "Int64.cast_signed x = signed_last_nbits x 64"
  by (rule UInt64_cast_correct[OF assms])

lemma marker_wrapper2_keeps_all_three_arguments:
  "MarkerWrapper2 (\<lambda>(a::int) b c. a + b + c) 1 2 3 = 6"
  by (simp add: MarkerWrapper2_def)

lemma marker_wrapper2t_keeps_the_third_argument_type:
  "MarkerWrapper2t (\<lambda>(_::unit) (_::nat) (c::int). c + 1) () 0 4 = 5"
  by (simp add: MarkerWrapper2t_def)

lemma marker_wrapper1i_is_pointwise_in_the_index_type:
  "MarkerWrapper1i
      (\<lambda>(_::unit) (P::nat \<Rightarrow> bool). \<exists>i. P i)
      () (\<lambda>i. i = 2)"
  by (simp add: MarkerWrapper1i_def)

lemma big_and_little_endian_interpret_the_same_bytes_differently:
  "BigEndian.merge_short 1 2 258 \<and>
   LittleEndian.merge_short 1 2 513 \<and>
   \<not> BigEndian.merge_short 1 2 513 \<and>
   \<not> LittleEndian.merge_short 1 2 258"
  by (simp add: BigEndian.merge_short_def LittleEndian.merge_short_def)

lemma big_endian_has_a_complete_CEndianSig_receipt:
  "BigEndian.merge_short x1 x2 y \<longleftrightarrow>
   BigEndian.merge_n_bytes 2 [x1,x2] y"
  by (rule BigEndian.merge_short_equiv_merge_n_bytes)

lemma little_endian_has_a_complete_CEndianSig_receipt:
  "LittleEndian.merge_short x1 x2 y \<longleftrightarrow>
   LittleEndian.merge_n_bytes 2 [x1,x2] y"
  by (rule LittleEndian.merge_short_equiv_merge_n_bytes)

end
