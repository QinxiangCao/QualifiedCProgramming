theory Array_Dimension_Cell_Test
  imports SimpleC_SL.Array3Lib SimpleC_SL.PtrArray2Lib
begin

text \<open>Rows and planes use the same scalar views, not fresh element
  dictionaries. These consumers keep ordinary sep_apply and cancel.\<close>

context Array3LibSig_Internal
begin

lemma int_row_split:
  assumes "0 \<le> i" "i < n"
  shows "IntArray2.full x n m rows \<star>\<^sub>p F |--
    IntArray.full (IntArray2.row_addr x m i) m (Znth i rows []) \<star>\<^sub>p
    IntArray2.missing_i x i 0 n m rows \<star>\<^sub>p F"
  by (sep_apply rule: IntArray2.full_split_to_missing_i[OF assms]; cancel)

lemma int_row_merge:
  assumes "0 \<le> i" "i < n"
  shows "IntArray.full (IntArray2.row_addr x m i) m row \<star>\<^sub>p
    IntArray2.missing_i x i 0 n m rows \<star>\<^sub>p F |--
    IntArray2.full x n m (replace_Znth i row rows) \<star>\<^sub>p F"
  by (sep_apply rule: IntArray2.missing_i_merge_to_full[OF assms]; cancel)

lemma int_plane_split:
  assumes "0 \<le> i" "i < n"
  shows "IntArray3.full x n m k planes \<star>\<^sub>p F |--
    IntArray2.full (IntArray3.plane_addr x m k i) m k (Znth i planes []) \<star>\<^sub>p
    IntArray3.missing_i x i 0 n m k planes \<star>\<^sub>p F"
  by (sep_apply rule: IntArray3.full_split_to_missing_i[OF assms]; cancel)

lemma int_plane_merge:
  assumes "0 \<le> i" "i < n"
  shows "IntArray2.full (IntArray3.plane_addr x m k i) m k plane \<star>\<^sub>p
    IntArray3.missing_i x i 0 n m k planes \<star>\<^sub>p F |--
    IntArray3.full x n m k (replace_Znth i plane planes) \<star>\<^sub>p F"
  by (sep_apply rule: IntArray3.missing_i_merge_to_full[OF assms]; cancel)

end

context PtrArray2LibSig_Internal
begin

lemma pointer_rows_exact_link:
  assumes "0 \<le> i" "i < n"
  shows "IntPtrArray2.full x n rows |-- exp (\<lambda>row_ptr :: addr.
    (store_ptr (x + i * ptr_size_Z) row_ptr \<star>\<^sub>p
      IntArray.full row_ptr (Zlength (Znth i rows [])) (Znth i rows []))
      \<star>\<^sub>p IntPtrArray2.missing_i x n i row_ptr rows)"
  by (sep_apply rule: IntPtrArray2.full_split_to_missing_i[OF assms]; cancel)

end

end
