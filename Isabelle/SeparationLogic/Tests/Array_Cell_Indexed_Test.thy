theory Array_Cell_Indexed_Test
  imports SimpleC_SL.ArrayLib
begin

text \<open>Public cell addressing and indexed folds do not select a program layout.
  The framed consumers exercise the ordinary separation-logic proof interface,
  not just equality of elaborated types.\<close>

ML \<open>
  val storage = ["arch_ptr_size", "arch_ptr_align", "arch_addr_max_unsigned",
    "join", "is_unit", "mstore", "mstore_noninit", "endian_bytes_eqm",
    "endian_n_bytes_to_Z", "endian_Z_to_n_bytes", "endian_merge_n_bytes",
    "endian_merge_short", "endian_merge_int", "endian_merge_int64"];
  val expected = storage @ ["sizeA", "cell", "undef_cell"];
  val _ = List.app (fn name =>
    if map (fn ((n, _), _) => n) (Locale.params_of @{theory} name) = expected
    then () else error ("An array acquired an indexed store or program layout: " ^ name))
    [@{locale Element_Cell_Operations_Internal}, @{locale ELEMENT_CELL_Internal},
     @{locale ArrayLib_Operations_Internal}, @{locale ArrayLib_Internal}];
\<close>

context ArrayLib_Operations_Internal
begin

lemma exact_cell_address: "at_index base i a = cell (base + i * sizeA) a"
  by simp

lemma exact_undefined_address: "undef_at base i = undef_cell (base + i * sizeA)"
  by simp

lemma shift_uses_arithmetic_only:
  "at_index (base + n * sizeA) i a --||-- at_index base (n+i) a"
  by (simp add: algebra_simps logic_equiv_def derivable1_def)

lemma segment_is_indexed:
  "seg base lo hi xs = indexed_seg (\<lambda>i. cell (base + i * sizeA)) lo hi xs"
  by (rule seg_def)

lemma full_is_indexed:
  "full base n xs = indexed_full (\<lambda>i. cell (base + i * sizeA)) n xs"
  by (rule full_def)

lemma missing_is_indexed:
  "missing_i base i lo hi xs =
    indexed_missing_i (\<lambda>j. cell (base + j * sizeA)) i lo hi xs"
  by (rule missing_i_def)

end

context ArrayLib_Internal
begin

lemma framed_public_merge:
  assumes "0 \<le> i" "i < n"
  shows "cell (x + i * sizeA) a \<star>\<^sub>p missing_i x i 0 n xs \<star>\<^sub>p F |--
    full x n (replace_Znth i a xs) \<star>\<^sub>p F"
  by (sep_apply rule: missing_i_merge_to_full[OF assms]; cancel)

lemma framed_public_split:
  assumes "0 \<le> i" "i < n"
  shows "full x n xs \<star>\<^sub>p F |--
    cell (x + i * sizeA) (Znth i xs d) \<star>\<^sub>p missing_i x i 0 n xs \<star>\<^sub>p F"
  by (sep_apply rule: full_split_to_missing_i[OF assms, of x xs d]; cancel)

end

context ArrayLibCoreSig_Internal
begin

lemma indexed_merge_has_no_cell_layout:
  assumes "0 \<le> i" "i < n"
  shows "P i a \<star>\<^sub>p indexed_missing_i P i 0 n xs |--
    indexed_full P n (replace_Znth i a xs)"
  by (sep_apply rule: indexed_missing_i_merge_to_full[OF assms]; cancel)

end

context ArrayLibSig_Internal
begin

lemma int_merge_store_notation:
  assumes "0 \<le> i" "i < n"
  shows "store_int (x + i * 4) a \<star>\<^sub>p IntArray.missing_i x i 0 n xs |--
    IntArray.full x n (replace_Znth i a xs)"
  by (sep_apply rule: IntArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

lemma pointer_merge_selected_architecture:
  assumes "0 \<le> i" "i < n"
  shows "store_ptr (x + i * ptr_size_Z) a \<star>\<^sub>p PtrArray.missing_i x i 0 n xs |--
    PtrArray.full x n (replace_Znth i a xs)"
  by (sep_apply rule: PtrArray.missing_i_merge_to_full[OF assms, of x a xs]; cancel)

end

end
