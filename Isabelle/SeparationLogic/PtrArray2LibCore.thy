theory PtrArray2LibCore
  imports "./ArrayLib"
begin

text \<open>Rocq mirror: SeparationLogic/PtrArray2LibCore.v.

The source functor receives an element-store implementation and also uses the
already constructed pointer-store array.  We retain those as two distinct
locale interpretations.  In particular, this theory does not assume a fixed
pointer width and does not identify the two element types.\<close>

locale PtrArray2LibCoreSig_Internal = ArrayLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"



locale PtrArray2LibCoreSig = ArrayLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: PtrArray2LibCoreSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

locale PtrArray2Lib_Operations_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  Element_Store_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale ElemArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeA storeA undefstoreA
  by unfold_locales

sublocale StorePtrAsElement_Internal: StorePtrAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale PtrArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 StorePtrAsElement_Internal.sizeA StorePtrAsElement_Internal.storeA StorePtrAsElement_Internal.undefstoreA
  by unfold_locales

end

locale PtrArray2Lib_Operations = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  Element_Store_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: PtrArray2Lib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



locale PtrArray2Lib_Internal = PtrArray2LibCoreSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  ELEMENT_STORE_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA +
  PtrArray2Lib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
      int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale ElemArray: ArrayLib_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end

locale PtrArray2Lib = PtrArray2LibCoreSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  ELEMENT_STORE arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA +
  PtrArray2Lib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes sizeA storeA undefstoreA
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and sizeA :: int
    and storeA :: "addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L"
    and undefstoreA :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
begin

sublocale retained?: PtrArray2Lib_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv sizeA storeA undefstoreA
  by unfold_locales

end



context PtrArray2Lib_Operations_Internal
begin

definition remove_Znth :: "int \<Rightarrow> 'b list \<Rightarrow> 'b list" where
  "remove_Znth i xs = take (nat i) xs @ drop (Suc (nat i)) xs"

end

context PtrArray2Lib_Internal
begin

lemma replace_nth_decomp:
  assumes "n < length xs"
  shows "replace_nth n xs v = take n xs @ v # drop (Suc n) xs"
  using assms unfolding replace_nth_def
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases n; simp)
qed

lemma replace_Znth_decomp:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "replace_Znth i v xs =
    take (nat i) xs @ v # drop (Suc (nat i)) xs"
  unfolding replace_Znth_def
  using assms replace_nth_decomp[where n = "nat i" and xs = xs and v = v]
  by (simp add: Zlength_def)

lemma replace_Znth_Znth:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "replace_Znth i (Znth i xs d) xs = xs"
proof -
  let ?n = "nat i"
  have bound: "?n < length xs" using assms by (simp add: Zlength_def)
  have nth: "Znth i xs d = xs ! ?n"
    using assms bound by (simp add: Znth_def)
  show ?thesis
    using replace_Znth_decomp[OF assms, where v = "Znth i xs d"]
      id_take_nth_drop[OF bound]
    by (simp add: nth)
qed

lemma Znth_combine:
  assumes "0 \<le> i" "i < Zlength xs" "Zlength xs = Zlength ys"
  shows "Znth i (zip xs ys) (dx,dy) = (Znth i xs dx, Znth i ys dy)"
proof -
  have ix: "nat i < length xs" using assms by (simp add: Zlength_def)
  have iy: "nat i < length ys" using assms by (simp add: Zlength_def)
  have iz: "nat i < length (zip xs ys)" using ix iy by simp
  show ?thesis using assms ix iy iz by (simp add: Znth_def)
qed

lemma combine_replace_Znth_r:
  assumes "0 \<le> i" "i < Zlength xs" "Zlength xs = Zlength ys"
  shows "zip xs (replace_Znth i v ys) =
    replace_Znth i (Znth i xs dx, v) (zip xs ys)"
proof -
  let ?n = "nat i"
  have ix: "?n < length xs" using assms by (simp add: Zlength_def)
  have iy: "?n < length ys" using assms by (simp add: Zlength_def)
  have iz: "?n < length (zip xs ys)" using ix iy by simp
  have xdec: "xs = take ?n xs @ xs ! ?n # drop (Suc ?n) xs"
    by (rule list_split_nth[OF ix])
  have take_len: "length (take ?n xs) = length (take ?n ys)"
    using ix iy by simp
  have nth: "Znth i xs dx = xs ! ?n"
    using assms ix by (simp add: Znth_def)
  have zip_replace:
      "replace_nth ?n (zip xs ys) (Znth i xs dx, v) =
        take ?n (zip xs ys) @ (Znth i xs dx, v) #
          drop (Suc ?n) (zip xs ys)"
    by (rule replace_nth_decomp[OF iz])
  have ys_replace:
      "replace_nth ?n ys v =
        take ?n ys @ v # drop (Suc ?n) ys"
    by (rule replace_nth_decomp[OF iy])
  let ?parts =
    "zip (take ?n xs) (take ?n ys) @
      (xs ! ?n, v) # zip (drop (Suc ?n) xs) (drop (Suc ?n) ys)"
  have left_parts: "zip xs (replace_nth ?n ys v) = ?parts"
  proof -
    have "zip xs (replace_nth ?n ys v) =
        zip (take ?n xs @ xs ! ?n # drop (Suc ?n) xs)
          (take ?n ys @ v # drop (Suc ?n) ys)"
      using xdec ys_replace by metis
    also have "... = ?parts"
      using take_len by (simp add: zip_append)
    finally show ?thesis .
  qed
  have right_parts:
      "replace_nth ?n (zip xs ys) (Znth i xs dx, v) = ?parts"
  proof -
    have "replace_nth ?n (zip xs ys) (Znth i xs dx, v) =
        take ?n (zip xs ys) @ (Znth i xs dx, v) #
          drop (Suc ?n) (zip xs ys)"
      by (rule zip_replace)
    also have "... = ?parts"
      by (simp only: take_zip drop_zip nth)
    finally show ?thesis .
  qed
  show ?thesis
    unfolding replace_Znth_def
    using left_parts right_parts by metis
qed

lemma single_to_iter_sepcon:
  "P |-- iter_sepcon [P]"
proof -
  have "P |-- P \<star>\<^sub>p emp" by (rule derivable1_sepcon_emp_r)
  moreover have "P \<star>\<^sub>p emp |-- emp \<star>\<^sub>p P"
    by (rule derivable1_sepcon_comm)
  ultimately show ?thesis
    unfolding iter_sepcon_def by (simp add: derivable1_trans)
qed

lemma iter_sepcon_single_to:
  "iter_sepcon [P] |-- P"
proof -
  have commute: "emp \<star>\<^sub>p P |-- P \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_comm)
  have eliminate: "P \<star>\<^sub>p emp |-- P"
    by (rule derivable1_sepcon_emp_l)
  have combined: "emp \<star>\<^sub>p P |-- P"
    by (rule derivable1_trans[OF commute eliminate])
  show ?thesis using combined by (simp add: iter_sepcon_def)
qed

lemma sepcon_swap_middle_left:
  "P \<star>\<^sub>p (Q \<star>\<^sub>p R) |-- (P \<star>\<^sub>p R) \<star>\<^sub>p Q"
proof -
  have a1: "P \<star>\<^sub>p (Q \<star>\<^sub>p R) |-- (P \<star>\<^sub>p Q) \<star>\<^sub>p R"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  have a2: "(P \<star>\<^sub>p Q) \<star>\<^sub>p R |-- R \<star>\<^sub>p (P \<star>\<^sub>p Q)"
    by (rule derivable1_sepcon_comm)
  have a3: "R \<star>\<^sub>p (P \<star>\<^sub>p Q) |-- (R \<star>\<^sub>p P) \<star>\<^sub>p Q"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  have a4: "(R \<star>\<^sub>p P) \<star>\<^sub>p Q |-- (P \<star>\<^sub>p R) \<star>\<^sub>p Q"
    by (rule derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl])
  show ?thesis using a1 a2 a3 a4 by (meson derivable1_trans)
qed

lemma sepcon_swap_middle_right:
  "(P \<star>\<^sub>p R) \<star>\<^sub>p Q |-- P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
proof -
  have a1: "(P \<star>\<^sub>p R) \<star>\<^sub>p Q |-- (R \<star>\<^sub>p P) \<star>\<^sub>p Q"
    by (rule derivable1_sepcon_mono[OF derivable1_sepcon_comm derivable1_refl])
  have a2: "(R \<star>\<^sub>p P) \<star>\<^sub>p Q |-- R \<star>\<^sub>p (P \<star>\<^sub>p Q)"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  have a3: "R \<star>\<^sub>p (P \<star>\<^sub>p Q) |-- (P \<star>\<^sub>p Q) \<star>\<^sub>p R"
    by (rule derivable1_sepcon_comm)
  have a4: "(P \<star>\<^sub>p Q) \<star>\<^sub>p R |-- P \<star>\<^sub>p (Q \<star>\<^sub>p R)"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  show ?thesis using a1 a2 a3 a4 by (meson derivable1_trans)
qed

lemma iter_sepcon_extract_middle:
  "iter_sepcon (xs @ P # zs) |-- P \<star>\<^sub>p iter_sepcon (xs @ zs)"
proof -
  have h1: "iter_sepcon (xs @ P # zs) |--
      iter_sepcon xs \<star>\<^sub>p iter_sepcon (P # zs)"
    using derivable1_sepcon_iter_sepcon2[of xs "P # zs"] by simp
  have h2: "iter_sepcon (P # zs) |--
      iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs"
    using derivable1_sepcon_iter_sepcon2[of "[P]" zs] by simp
  have h3: "iter_sepcon xs \<star>\<^sub>p iter_sepcon (P # zs) |--
      iter_sepcon xs \<star>\<^sub>p (iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl h2])
  have h4: "iter_sepcon xs \<star>\<^sub>p
      (iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs) |--
      (iter_sepcon xs \<star>\<^sub>p iter_sepcon zs) \<star>\<^sub>p iter_sepcon [P]"
    by (rule sepcon_swap_middle_left)
  have h5: "(iter_sepcon xs \<star>\<^sub>p iter_sepcon zs) \<star>\<^sub>p
      iter_sepcon [P] |-- iter_sepcon (xs @ zs) \<star>\<^sub>p P"
    by (rule derivable1_sepcon_mono[OF
          derivable1_sepcon_iter_sepcon1 iter_sepcon_single_to])
  have h6: "iter_sepcon (xs @ zs) \<star>\<^sub>p P |--
      P \<star>\<^sub>p iter_sepcon (xs @ zs)"
    by (rule derivable1_sepcon_comm)
  show ?thesis using h1 h3 h4 h5 h6 by (meson derivable1_trans)
qed

lemma iter_sepcon_insert_middle:
  "P \<star>\<^sub>p iter_sepcon (xs @ zs) |-- iter_sepcon (xs @ P # zs)"
proof -
  have h1: "P \<star>\<^sub>p iter_sepcon (xs @ zs) |--
      iter_sepcon (xs @ zs) \<star>\<^sub>p P"
    by (rule derivable1_sepcon_comm)
  have h2: "iter_sepcon (xs @ zs) \<star>\<^sub>p P |--
      (iter_sepcon xs \<star>\<^sub>p iter_sepcon zs) \<star>\<^sub>p P"
    by (rule derivable1_sepcon_mono[OF derivable1_sepcon_iter_sepcon2 derivable1_refl])
  have h3: "(iter_sepcon xs \<star>\<^sub>p iter_sepcon zs) \<star>\<^sub>p P |--
      iter_sepcon xs \<star>\<^sub>p (P \<star>\<^sub>p iter_sepcon zs)"
    by (rule sepcon_swap_middle_right)
  have h4: "iter_sepcon xs \<star>\<^sub>p (P \<star>\<^sub>p iter_sepcon zs) |--
      iter_sepcon xs \<star>\<^sub>p (iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs)"
    by (rule derivable1_sepcon_mono[OF derivable1_refl],
        rule derivable1_sepcon_mono[OF single_to_iter_sepcon derivable1_refl])
  have h5: "iter_sepcon xs \<star>\<^sub>p
      (iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs) |--
      iter_sepcon xs \<star>\<^sub>p iter_sepcon (P # zs)"
  proof -
    have tail: "iter_sepcon [P] \<star>\<^sub>p iter_sepcon zs |--
        iter_sepcon (P # zs)"
      using derivable1_sepcon_iter_sepcon1[of "[P]" zs] by simp
    show ?thesis by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
  qed
  have h6: "iter_sepcon xs \<star>\<^sub>p iter_sepcon (P # zs) |--
      iter_sepcon (xs @ P # zs)"
    using derivable1_sepcon_iter_sepcon1[of xs "P # zs"] by simp
  show ?thesis using h1 h2 h3 h4 h5 h6 by (meson derivable1_trans)
qed

lemma iter_sepcon_split_remove_Znth:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "iter_sepcon (map P xs) |--
    P (Znth i xs d) \<star>\<^sub>p iter_sepcon (map P (remove_Znth i xs))"
proof -
  let ?n = "nat i"
  have bound: "?n < length xs" using assms by (simp add: Zlength_def)
  have decomp: "xs = take ?n xs @ xs ! ?n # drop (Suc ?n) xs"
    by (rule list_split_nth[OF bound])
  have nth: "Znth i xs d = xs ! ?n"
    using assms bound by (simp add: Znth_def)
  have mapped:
    "map P xs = map P (take ?n xs) @
      P (xs ! ?n) # map P (drop (Suc ?n) xs)"
  proof -
    have mapped_decomp:
      "map P xs = map P (take ?n xs @ xs ! ?n # drop (Suc ?n) xs)"
      by (rule arg_cong[OF decomp])
    show ?thesis using mapped_decomp
      by (simp only: map_append list.map)
  qed
  have removed:
    "remove_Znth i xs = take ?n xs @ drop (Suc ?n) xs"
    by (simp add: remove_Znth_def)
  show ?thesis
    unfolding mapped removed nth map_append list.map
    by (rule iter_sepcon_extract_middle)
qed

lemma iter_sepcon_merge_remove_Znth:
  assumes "0 \<le> i" "i < Zlength xs"
  shows "P v \<star>\<^sub>p iter_sepcon (map P (remove_Znth i xs)) |--
    iter_sepcon (map P (replace_Znth i v xs))"
proof -
  let ?n = "nat i"
  have bound: "?n < length xs" using assms by (simp add: Zlength_def)
  have rep: "replace_Znth i v xs = take ?n xs @ v # drop (Suc ?n) xs"
    using replace_Znth_decomp[OF assms] .
  show ?thesis
    unfolding remove_Znth_def rep
    by (simp only: map_append list.map; rule iter_sepcon_insert_middle)
qed

end

context PtrArray2Lib_Operations_Internal
begin

definition row_block :: "(addr \<times> 'a list) \<Rightarrow> 'm Model_L" where
  "row_block pr = ElemArray.full (fst pr) (Zlength (snd pr)) (snd pr)"

definition mixed_row_block :: "(addr \<times> 'a option list) \<Rightarrow> 'm Model_L" where
  "mixed_row_block pr =
    ElemArray.mixed_full (fst pr) (Zlength (snd pr)) (snd pr)"

definition row_blocks :: "addr list \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "row_blocks row_ptrs rows = iter_sepcon (map row_block (zip row_ptrs rows))"

definition mixed_row_blocks ::
  "addr list \<Rightarrow> 'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_row_blocks row_ptrs rows =
    iter_sepcon (map mixed_row_block (zip row_ptrs rows))"

definition row_blocks_missing_i ::
  "int \<Rightarrow> addr list \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "row_blocks_missing_i i row_ptrs rows =
    iter_sepcon (map row_block (remove_Znth i (zip row_ptrs rows)))"

definition mixed_row_blocks_missing_i ::
  "int \<Rightarrow> addr list \<Rightarrow> 'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_row_blocks_missing_i i row_ptrs rows =
    iter_sepcon (map mixed_row_block (remove_Znth i (zip row_ptrs rows)))"

definition full :: "addr \<Rightarrow> int \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "full x n rows = exp (\<lambda>row_ptrs :: addr list.
    \<lceil>Zlength row_ptrs = n \<and> Zlength rows = n\<rceil>\<^sub>p &&
      (PtrArray.full x n row_ptrs \<star>\<^sub>p row_blocks row_ptrs rows))"

definition missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> 'a list list \<Rightarrow> 'm Model_L" where
  "missing_i x n i row_ptr rows = exp (\<lambda>row_ptrs :: addr list.
    \<lceil>Zlength row_ptrs = n \<and> Zlength rows = n \<and>
       row_ptr = Znth i row_ptrs 0\<rceil>\<^sub>p &&
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows))"

definition mixed_full ::
  "addr \<Rightarrow> int \<Rightarrow> 'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_full x n rows = exp (\<lambda>row_ptrs :: addr list.
    \<lceil>Zlength row_ptrs = n \<and> Zlength rows = n\<rceil>\<^sub>p &&
      (PtrArray.full x n row_ptrs \<star>\<^sub>p mixed_row_blocks row_ptrs rows))"

definition mixed_missing_i ::
  "addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> addr \<Rightarrow>
    'a option list list \<Rightarrow> 'm Model_L" where
  "mixed_missing_i x n i row_ptr rows = exp (\<lambda>row_ptrs :: addr list.
    \<lceil>Zlength row_ptrs = n \<and> Zlength rows = n \<and>
       row_ptr = Znth i row_ptrs 0\<rceil>\<^sub>p &&
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows))"

definition undef_full :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "undef_full x n = PtrArray.undef_full x n"

end

context PtrArray2Lib_Internal
begin

lemma full_Zlength:
  "full x n rows |-- \<lceil>Zlength rows = n\<rceil>\<^sub>p"
  unfolding full_def derivable1_def exp_def andp_def coq_prop_def by blast

lemma mixed_full_Zlength:
  "mixed_full x n rows |-- \<lceil>Zlength rows = n\<rceil>\<^sub>p"
  unfolding mixed_full_def derivable1_def exp_def andp_def coq_prop_def by blast

lemma undef_full_valid:
  "undef_full x n |-- \<lceil>0 \<le> n\<rceil>\<^sub>p"
proof (cases "0 \<le> n")
  case True
  show ?thesis using True unfolding derivable1_def coq_prop_def by blast
next
  case False
  have nat_zero: "nat n = 0" using False by simp
  show ?thesis using False
    unfolding undef_full_def PtrArray.undef_full_def store_undef_array_def
      nat_zero store_undef_array_rec.simps derivable1_def andp_def coq_prop_def
    by auto
qed

lemma Zlength_combine_eq:
  assumes "Zlength xs = Zlength ys"
  shows "Zlength (zip xs ys) = Zlength xs"
  using assms by (simp add: Zlength_def)

lemma row_blocks_split_to_missing_i:
  assumes "0 \<le> i" "i < Zlength row_ptrs"
    "Zlength row_ptrs = Zlength rows"
  shows "row_blocks row_ptrs rows |--
    ElemArray.full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
      (Znth i rows []) \<star>\<^sub>p row_blocks_missing_i i row_ptrs rows"
proof -
  have range: "0 \<le> i \<and> i < Zlength (zip row_ptrs rows)"
    using assms Zlength_combine_eq[OF assms(3)] by simp
  have nth: "Znth i (zip row_ptrs rows) (0,[]) =
      (Znth i row_ptrs 0, Znth i rows [])"
    using Znth_combine[OF assms(1,2,3)] .
  show ?thesis
    unfolding row_blocks_def row_blocks_missing_i_def row_block_def
    using iter_sepcon_split_remove_Znth
      [OF conjunct1[OF range] conjunct2[OF range], of row_block "(0,[])",
        unfolded row_block_def]
    by (simp add: nth)
qed

lemma mixed_row_blocks_split_to_missing_i:
  assumes "0 \<le> i" "i < Zlength row_ptrs"
    "Zlength row_ptrs = Zlength rows"
  shows "mixed_row_blocks row_ptrs rows |--
    ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
      (Znth i rows []) \<star>\<^sub>p mixed_row_blocks_missing_i i row_ptrs rows"
proof -
  have range: "0 \<le> i \<and> i < Zlength (zip row_ptrs rows)"
    using assms Zlength_combine_eq[OF assms(3)] by simp
  have nth: "Znth i (zip row_ptrs rows) (0,[]) =
      (Znth i row_ptrs 0, Znth i rows [])"
    using Znth_combine[OF assms(1,2,3)] .
  show ?thesis
    unfolding mixed_row_blocks_def mixed_row_blocks_missing_i_def mixed_row_block_def
    using iter_sepcon_split_remove_Znth
      [OF conjunct1[OF range] conjunct2[OF range], of mixed_row_block "(0,[])",
        unfolded mixed_row_block_def]
    by (simp add: nth)
qed

lemma row_blocks_missing_i_merge_to_full:
  assumes "0 \<le> i" "i < Zlength row_ptrs"
    "Zlength row_ptrs = Zlength rows"
  shows "ElemArray.full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
      row_blocks_missing_i i row_ptrs rows |--
    row_blocks row_ptrs (replace_Znth i row rows)"
proof -
  have range: "0 \<le> i \<and> i < Zlength (zip row_ptrs rows)"
    using assms Zlength_combine_eq[OF assms(3)] by simp
  have zip_replace: "zip row_ptrs (replace_Znth i row rows) =
      replace_Znth i (Znth i row_ptrs 0,row) (zip row_ptrs rows)"
    using combine_replace_Znth_r[OF assms(1,2,3), of row 0] .
  show ?thesis
    unfolding row_blocks_def row_blocks_missing_i_def row_block_def zip_replace
    using iter_sepcon_merge_remove_Znth
      [OF conjunct1[OF range] conjunct2[OF range],
        of row_block "(Znth i row_ptrs 0,row)", unfolded row_block_def]
    by simp
qed

lemma mixed_row_blocks_missing_i_merge_to_full:
  assumes "0 \<le> i" "i < Zlength row_ptrs"
    "Zlength row_ptrs = Zlength rows"
  shows "ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
      mixed_row_blocks_missing_i i row_ptrs rows |--
    mixed_row_blocks row_ptrs (replace_Znth i row rows)"
proof -
  have range: "0 \<le> i \<and> i < Zlength (zip row_ptrs rows)"
    using assms Zlength_combine_eq[OF assms(3)] by simp
  have zip_replace: "zip row_ptrs (replace_Znth i row rows) =
      replace_Znth i (Znth i row_ptrs 0,row) (zip row_ptrs rows)"
    using combine_replace_Znth_r[OF assms(1,2,3), of row 0] .
  show ?thesis
    unfolding mixed_row_blocks_def mixed_row_blocks_missing_i_def mixed_row_block_def
      zip_replace
    using iter_sepcon_merge_remove_Znth
      [OF conjunct1[OF range] conjunct2[OF range], of mixed_row_block
      "(Znth i row_ptrs 0,row)", unfolded mixed_row_block_def]
    by simp
qed

lemma store_array_rec_split_to_missing_i:
  assumes "lo \<le> i" "i < hi"
  shows "store_array_rec storeA x lo hi xs |--
    storeA x i (Znth (i-lo) xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeA x i lo hi xs"
  using assms
proof (induction xs arbitrary: lo)
  case Nil
  have neq: "lo \<noteq> hi" using Nil.prems by linarith
  show ?case
    unfolding store_array_rec.simps store_array_missing_i_rec.simps
      derivable1_def sepcon_def andp_def coq_prop_def
    using neq by simp
next
  case (Cons a xs)
  show ?case
  proof (cases "i=lo")
    case True
    have tail: "store_array_rec storeA x (lo+1) hi xs |--
        store_array_missing_i_rec storeA x i lo hi (a#xs)"
      using True
      unfolding store_array_missing_i_rec.simps derivable1_def
        orp_def andp_def coq_prop_def by blast
    have mono: "storeA x lo a \<star>\<^sub>p store_array_rec storeA x (lo+1) hi xs |--
        storeA x lo a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i lo hi (a#xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl tail])
    with True show ?thesis by (simp add: Znth_def)
  next
    case False
    have lower: "lo+1 \<le> i" using Cons.prems False by linarith
    have ih: "store_array_rec storeA x (lo+1) hi xs |--
        storeA x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs"
      by (rule Cons.IH[OF lower Cons.prems(2)])
    have step1: "storeA x lo a \<star>\<^sub>p store_array_rec storeA x (lo+1) hi xs |--
        storeA x lo a \<star>\<^sub>p
          (storeA x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    have step2: "storeA x lo a \<star>\<^sub>p
          (storeA x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) |--
        (storeA x lo a \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) \<star>\<^sub>p
          storeA x i (Znth (i-(lo+1)) xs d)"
      by (rule sepcon_swap_middle_left)
    have branch: "storeA x lo a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs |--
        (((\<lceil>(i=lo)\<rceil>\<^sub>p) && (store_array_rec storeA x (lo+1) hi xs)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((storeA x lo a) \<star>\<^sub>p (store_array_missing_i_rec storeA x i (lo+1) hi xs))))"
    proof -
      have greater: "i > lo" using lower by linarith
      show ?thesis using greater
        unfolding derivable1_def orp_def andp_def coq_prop_def by blast
    qed
    have branch_folded: "storeA x lo a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs |--
        store_array_missing_i_rec storeA x i lo hi (a#xs)"
      using branch unfolding store_array_missing_i_rec.simps .
    have step3: "(storeA x lo a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs) \<star>\<^sub>p
          storeA x i (Znth (i-(lo+1)) xs d) |--
        store_array_missing_i_rec storeA x i lo hi (a#xs) \<star>\<^sub>p
          storeA x i (Znth (i-(lo+1)) xs d)"
      by (rule derivable1_sepcon_mono[OF branch_folded derivable1_refl])
    have step4: "store_array_missing_i_rec storeA x i lo hi (a#xs) \<star>\<^sub>p
          storeA x i (Znth (i-(lo+1)) xs d) |--
        storeA x i (Znth (i-(lo+1)) xs d) \<star>\<^sub>p
          store_array_missing_i_rec storeA x i lo hi (a#xs)"
      by (rule derivable1_sepcon_comm)
    have nth: "Znth (i-lo) (a#xs) d = Znth (i-(lo+1)) xs d"
    proof -
      have nonnegative: "0 \<le> i-(lo+1)" using lower by linarith
      have index: "i-lo = (i-(lo+1))+1" by linarith
      show ?thesis using nonnegative unfolding index by (simp add: Znth_cons algebra_simps)
    qed
    show ?thesis
      unfolding store_array_rec.simps nth
      using step1 step2 step3 step4
      by (meson derivable1_trans)
  qed
qed

lemma store_array_split_to_missing_i:
  assumes "0 \<le> i" "i < n"
  shows "store_array storeA x n xs |--
    storeA x i (Znth i xs d) \<star>\<^sub>p
      store_array_missing_i_rec storeA x i 0 n xs"
  unfolding store_array_def
  using store_array_rec_split_to_missing_i[OF assms] by simp

lemma store_array_missing_i_merge_to_rec:
  assumes "lo \<le> i" "i < hi"
  shows "storeA x i a \<star>\<^sub>p
      store_array_missing_i_rec storeA x i lo hi xs |--
    store_array_rec storeA x lo hi (replace_Znth (i-lo) a xs)"
  using assms
proof (induction xs arbitrary: lo)
  case Nil
  then show ?case
    unfolding store_array_missing_i_rec.simps derivable1_def
      sepcon_def orp_def andp_def coq_prop_def
    by simp
next
  case (Cons b xs)
  show ?case
  proof (cases "i=lo")
    case True
    have branch: "store_array_missing_i_rec storeA x i lo hi (b#xs) |--
        store_array_rec storeA x (lo+1) hi xs"
      using True
      unfolding store_array_missing_i_rec.simps derivable1_def
        orp_def andp_def coq_prop_def by blast
    have mono: "storeA x i a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i lo hi (b#xs) |--
        storeA x i a \<star>\<^sub>p store_array_rec storeA x (lo+1) hi xs"
      by (rule derivable1_sepcon_mono[OF derivable1_refl branch])
    with True show ?thesis
      by (simp add: replace_Znth_def replace_nth_def)
  next
    case False
    have lower: "lo+1 \<le> i" using Cons.prems False by linarith
    have greater: "i > lo" using lower by linarith
    have branch: "store_array_missing_i_rec storeA x i lo hi (b#xs) |--
        storeA x lo b \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs"
      using greater unfolding store_array_missing_i_rec.simps
        derivable1_def orp_def andp_def coq_prop_def by blast
    have step1: "storeA x i a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i lo hi (b#xs) |--
        storeA x i a \<star>\<^sub>p
          (storeA x lo b \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl branch])
    have step2: "storeA x i a \<star>\<^sub>p
          (storeA x lo b \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) |--
        storeA x lo b \<star>\<^sub>p
          (storeA x i a \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs)"
    proof -
      have x1: "storeA x i a \<star>\<^sub>p
          (storeA x lo b \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) |--
          (storeA x i a \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) \<star>\<^sub>p
           storeA x lo b"
        by (rule sepcon_swap_middle_left)
      show ?thesis using x1 derivable1_sepcon_comm by (meson derivable1_trans)
    qed
    have ih: "storeA x i a \<star>\<^sub>p
          store_array_missing_i_rec storeA x i (lo+1) hi xs |--
        store_array_rec storeA x (lo+1) hi
          (replace_Znth (i-(lo+1)) a xs)"
      by (rule Cons.IH[OF lower Cons.prems(2)])
    have step3: "storeA x lo b \<star>\<^sub>p
          (storeA x i a \<star>\<^sub>p
           store_array_missing_i_rec storeA x i (lo+1) hi xs) |--
        storeA x lo b \<star>\<^sub>p
          store_array_rec storeA x (lo+1) hi
            (replace_Znth (i-(lo+1)) a xs)"
      by (rule derivable1_sepcon_mono[OF derivable1_refl ih])
    have idx_nonnegative: "0 \<le> i-lo" using Cons.prems by linarith
    have tail_nonnegative: "0 \<le> i-(lo+1)" using lower by linarith
    have index: "i-lo = (i-(lo+1))+1" by linarith
    have nat_shift: "nat (i-lo) = Suc (nat (i-(lo+1)))"
      using tail_nonnegative index by simp
    have replace: "replace_Znth (i-lo) a (b#xs) =
        b # replace_Znth (i-(lo+1)) a xs"
      unfolding replace_Znth_def replace_nth_def nat_shift by simp
    show ?thesis
      unfolding replace store_array_rec.simps
      using step1 step2 step3
      by (meson derivable1_trans)
  qed
qed

lemma store_array_missing_i_merge_to_array:
  assumes "0 \<le> i" "i < n"
  shows "storeA x i a \<star>\<^sub>p
      store_array_missing_i_rec storeA x i 0 n xs |--
    store_array storeA x n (replace_Znth i a xs)"
  unfolding store_array_def
  using store_array_missing_i_merge_to_rec[OF assms] by simp

lemma sepcon_interchange:
  "(P \<star>\<^sub>p Q) \<star>\<^sub>p (R \<star>\<^sub>p S) |--
    (P \<star>\<^sub>p R) \<star>\<^sub>p (Q \<star>\<^sub>p S)"
proof -
  have h1: "(P \<star>\<^sub>p Q) \<star>\<^sub>p (R \<star>\<^sub>p S) |--
      P \<star>\<^sub>p (Q \<star>\<^sub>p (R \<star>\<^sub>p S))"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  have h2: "Q \<star>\<^sub>p (R \<star>\<^sub>p S) |--
      R \<star>\<^sub>p (Q \<star>\<^sub>p S)"
  proof -
    have "Q \<star>\<^sub>p (R \<star>\<^sub>p S) |--
        (Q \<star>\<^sub>p S) \<star>\<^sub>p R"
      by (rule sepcon_swap_middle_left)
    then show ?thesis using derivable1_sepcon_comm by (meson derivable1_trans)
  qed
  have h3: "P \<star>\<^sub>p (Q \<star>\<^sub>p (R \<star>\<^sub>p S)) |--
      P \<star>\<^sub>p (R \<star>\<^sub>p (Q \<star>\<^sub>p S))"
    by (rule derivable1_sepcon_mono[OF derivable1_refl h2])
  have h4: "P \<star>\<^sub>p (R \<star>\<^sub>p (Q \<star>\<^sub>p S)) |--
      (P \<star>\<^sub>p R) \<star>\<^sub>p (Q \<star>\<^sub>p S)"
    using logic_equiv_sepcon_assoc unfolding logic_equiv_def by blast
  show ?thesis using h1 h3 h4 by (meson derivable1_trans)
qed

lemma full_split_to_missing_i:
  assumes "0 \<le> i" "i < n"
  shows "full x n rows |-- exp (\<lambda>row_ptr :: addr.
    (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
      ElemArray.full row_ptr (Zlength (Znth i rows [])) (Znth i rows []))
      \<star>\<^sub>p missing_i x n i row_ptr rows)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> full x n rows"
  then obtain row_ptrs where lengths:
      "Zlength row_ptrs=n" "Zlength rows=n"
    and spatial: "w \<in> PtrArray.full x n row_ptrs \<star>\<^sub>p
      row_blocks row_ptrs rows"
    unfolding full_def exp_def andp_def coq_prop_def by blast
  have iptrs: "0 \<le> i" "i < Zlength row_ptrs" using assms lengths by auto
  have lens: "Zlength row_ptrs = Zlength rows" using lengths by simp
  have ptr_split: "PtrArray.full x n row_ptrs |--
      StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
        PtrArray.missing_i x i 0 n row_ptrs"
    by (rule PtrArray.full_split_to_missing_i[OF assms])
  have row_split: "row_blocks row_ptrs rows |--
      ElemArray.full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows []) \<star>\<^sub>p
      row_blocks_missing_i i row_ptrs rows"
    by (rule row_blocks_split_to_missing_i[OF iptrs lens])
  have split: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       PtrArray.missing_i x i 0 n row_ptrs) \<star>\<^sub>p
      (ElemArray.full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows []) \<star>\<^sub>p row_blocks_missing_i i row_ptrs rows)"
    using derivable1_sepcon_mono[OF ptr_split row_split]
      spatial unfolding derivable1_def by blast
  have reordered: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows [])) \<star>\<^sub>p
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows)"
    using sepcon_interchange split unfolding derivable1_def by blast
  have missing: "PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows |--
      missing_i x n i (Znth i row_ptrs 0) rows"
    unfolding missing_i_def derivable1_def exp_def andp_def coq_prop_def
    using lengths by blast
  have final: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows [])) \<star>\<^sub>p
       missing_i x n i (Znth i row_ptrs 0) rows"
    using derivable1_sepcon_mono[OF derivable1_refl missing]
      reordered unfolding derivable1_def by blast
  show "w \<in> exp (\<lambda>row_ptr.
      (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
       ElemArray.full row_ptr (Zlength (Znth i rows [])) (Znth i rows []))
       \<star>\<^sub>p missing_i x n i row_ptr rows)"
    unfolding exp_def using final by blast
qed

lemma missing_i_merge_to_full:
  assumes "0 \<le> i" "i < n"
  shows "(StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
      ElemArray.full row_ptr (Zlength row) row) \<star>\<^sub>p
      missing_i x n i row_ptr rows |--
    full x n (replace_Znth i row rows)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in>
      (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
       ElemArray.full row_ptr (Zlength row) row) \<star>\<^sub>p
      missing_i x n i row_ptr rows"
  then obtain wa wm where out: "join wa wm w"
    and value_part: "wa \<in> StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
        ElemArray.full row_ptr (Zlength row) row"
    and missing_member: "wm \<in> missing_i x n i row_ptr rows"
    unfolding sepcon_def by blast
  from missing_member obtain row_ptrs where lengths:
      "Zlength row_ptrs=n" "Zlength rows=n"
    and row_ptr: "row_ptr=Znth i row_ptrs 0"
    and missing_spatial: "wm \<in> PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
      row_blocks_missing_i i row_ptrs rows"
    unfolding missing_i_def exp_def andp_def coq_prop_def by blast
  have four: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.full (Znth i row_ptrs 0) (Zlength row) row) \<star>\<^sub>p
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows)"
    using out value_part missing_spatial row_ptr unfolding sepcon_def by blast
  have reordered: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       PtrArray.missing_i x i 0 n row_ptrs) \<star>\<^sub>p
      (ElemArray.full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows)"
    using sepcon_interchange four unfolding derivable1_def by blast
  have ptr_merge: "StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
      PtrArray.missing_i x i 0 n row_ptrs |--
      PtrArray.full x n (replace_Znth i (Znth i row_ptrs 0) row_ptrs)"
    by (rule PtrArray.missing_i_merge_to_full[OF assms])
  have iptrs: "0 \<le> i" "i < Zlength row_ptrs" using assms lengths by auto
  have lens: "Zlength row_ptrs = Zlength rows" using lengths by simp
  have row_merge: "ElemArray.full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
       row_blocks_missing_i i row_ptrs rows |--
      row_blocks row_ptrs (replace_Znth i row rows)"
    by (rule row_blocks_missing_i_merge_to_full[OF iptrs lens])
  have spatial: "w \<in>
      PtrArray.full x n (replace_Znth i (Znth i row_ptrs 0) row_ptrs) \<star>\<^sub>p
      row_blocks row_ptrs (replace_Znth i row rows)"
    using derivable1_sepcon_mono[OF ptr_merge row_merge]
      reordered unfolding derivable1_def by blast
  have ptr_replace: "replace_Znth i (Znth i row_ptrs 0) row_ptrs = row_ptrs"
    by (rule replace_Znth_Znth[OF iptrs])
  have spatial_replaced: "w \<in>
      PtrArray.full x n row_ptrs \<star>\<^sub>p
      row_blocks row_ptrs (replace_Znth i row rows)"
    using spatial unfolding ptr_replace .
  have new_lengths: "Zlength (replace_Znth i row rows) = n"
    using lengths by (simp add: replace_Znth_def replace_nth_def Zlength_def)
  show "w \<in> full x n (replace_Znth i row rows)"
    unfolding full_def exp_def andp_def coq_prop_def ptr_replace
    using lengths new_lengths spatial_replaced by blast
qed

lemma mixed_full_split_to_mixed_missing_i:
  assumes "0 \<le> i" "i < n"
  shows "mixed_full x n rows |-- exp (\<lambda>row_ptr :: addr.
    (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
      ElemArray.mixed_full row_ptr (Zlength (Znth i rows [])) (Znth i rows []))
      \<star>\<^sub>p mixed_missing_i x n i row_ptr rows)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in> mixed_full x n rows"
  then obtain row_ptrs where lengths:
      "Zlength row_ptrs=n" "Zlength rows=n"
    and spatial: "w \<in> PtrArray.full x n row_ptrs \<star>\<^sub>p
      mixed_row_blocks row_ptrs rows"
    unfolding mixed_full_def exp_def andp_def coq_prop_def by blast
  have iptrs: "0 \<le> i" "i < Zlength row_ptrs" using assms lengths by auto
  have lens: "Zlength row_ptrs = Zlength rows" using lengths by simp
  have ptr_split: "PtrArray.full x n row_ptrs |--
      StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
        PtrArray.missing_i x i 0 n row_ptrs"
    by (rule PtrArray.full_split_to_missing_i[OF assms])
  have row_split: "mixed_row_blocks row_ptrs rows |--
      ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows []) \<star>\<^sub>p
      mixed_row_blocks_missing_i i row_ptrs rows"
    by (rule mixed_row_blocks_split_to_missing_i[OF iptrs lens])
  have split: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       PtrArray.missing_i x i 0 n row_ptrs) \<star>\<^sub>p
      (ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows []) \<star>\<^sub>p mixed_row_blocks_missing_i i row_ptrs rows)"
    using derivable1_sepcon_mono[OF ptr_split row_split]
      spatial unfolding derivable1_def by blast
  have reordered: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows [])) \<star>\<^sub>p
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows)"
    using sepcon_interchange split unfolding derivable1_def by blast
  have missing: "PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows |--
      mixed_missing_i x n i (Znth i row_ptrs 0) rows"
    unfolding mixed_missing_i_def derivable1_def exp_def andp_def coq_prop_def
    using lengths by blast
  have final: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength (Znth i rows []))
        (Znth i rows [])) \<star>\<^sub>p
       mixed_missing_i x n i (Znth i row_ptrs 0) rows"
    using derivable1_sepcon_mono[OF derivable1_refl missing]
      reordered unfolding derivable1_def by blast
  show "w \<in> exp (\<lambda>row_ptr.
      (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
       ElemArray.mixed_full row_ptr (Zlength (Znth i rows [])) (Znth i rows []))
       \<star>\<^sub>p mixed_missing_i x n i row_ptr rows)"
    unfolding exp_def using final by blast
qed

lemma mixed_missing_i_merge_to_mixed_full:
  assumes "0 \<le> i" "i < n"
  shows "(StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
      ElemArray.mixed_full row_ptr (Zlength row) row) \<star>\<^sub>p
      mixed_missing_i x n i row_ptr rows |--
    mixed_full x n (replace_Znth i row rows)"
proof (unfold derivable1_def, intro allI impI)
  fix w
  assume source: "w \<in>
      (StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
       ElemArray.mixed_full row_ptr (Zlength row) row) \<star>\<^sub>p
      mixed_missing_i x n i row_ptr rows"
  then obtain wa wm where out: "join wa wm w"
    and value_part: "wa \<in> StorePtrAsElement_Internal.storeA x i row_ptr \<star>\<^sub>p
        ElemArray.mixed_full row_ptr (Zlength row) row"
    and missing_member: "wm \<in> mixed_missing_i x n i row_ptr rows"
    unfolding sepcon_def by blast
  from missing_member obtain row_ptrs where lengths:
      "Zlength row_ptrs=n" "Zlength rows=n"
    and row_ptr: "row_ptr=Znth i row_ptrs 0"
    and missing_spatial: "wm \<in> PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
      mixed_row_blocks_missing_i i row_ptrs rows"
    unfolding mixed_missing_i_def exp_def andp_def coq_prop_def by blast
  have four: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength row) row) \<star>\<^sub>p
      (PtrArray.missing_i x i 0 n row_ptrs \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows)"
    using out value_part missing_spatial row_ptr unfolding sepcon_def by blast
  have reordered: "w \<in>
      (StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
       PtrArray.missing_i x i 0 n row_ptrs) \<star>\<^sub>p
      (ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows)"
    using sepcon_interchange four unfolding derivable1_def by blast
  have ptr_merge: "StorePtrAsElement_Internal.storeA x i (Znth i row_ptrs 0) \<star>\<^sub>p
      PtrArray.missing_i x i 0 n row_ptrs |--
      PtrArray.full x n (replace_Znth i (Znth i row_ptrs 0) row_ptrs)"
    by (rule PtrArray.missing_i_merge_to_full[OF assms])
  have iptrs: "0 \<le> i" "i < Zlength row_ptrs" using assms lengths by auto
  have lens: "Zlength row_ptrs = Zlength rows" using lengths by simp
  have row_merge: "ElemArray.mixed_full (Znth i row_ptrs 0) (Zlength row) row \<star>\<^sub>p
       mixed_row_blocks_missing_i i row_ptrs rows |--
      mixed_row_blocks row_ptrs (replace_Znth i row rows)"
    by (rule mixed_row_blocks_missing_i_merge_to_full[OF iptrs lens])
  have spatial: "w \<in>
      PtrArray.full x n (replace_Znth i (Znth i row_ptrs 0) row_ptrs) \<star>\<^sub>p
      mixed_row_blocks row_ptrs (replace_Znth i row rows)"
    using derivable1_sepcon_mono[OF ptr_merge row_merge]
      reordered unfolding derivable1_def by blast
  have ptr_replace: "replace_Znth i (Znth i row_ptrs 0) row_ptrs = row_ptrs"
    by (rule replace_Znth_Znth[OF iptrs])
  have spatial_replaced: "w \<in>
      PtrArray.full x n row_ptrs \<star>\<^sub>p
      mixed_row_blocks row_ptrs (replace_Znth i row rows)"
    using spatial unfolding ptr_replace .
  have new_lengths: "Zlength (replace_Znth i row rows) = n"
    using lengths by (simp add: replace_Znth_def replace_nth_def Zlength_def)
  show "w \<in> mixed_full x n (replace_Znth i row rows)"
    unfolding mixed_full_def exp_def andp_def coq_prop_def ptr_replace
    using lengths new_lengths spatial_replaced by blast
qed

end

end
