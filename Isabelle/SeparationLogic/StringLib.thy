theory StringLib imports "./ArrayLib" "HOL-Library.Code_Target_Nat" begin

text \<open>Rocq mirror: SeparationLogic/StringLib.v. HOL string is an 8-bit char list, not Unicode text.\<close>

locale StringLib_Operations_Internal = ArrayLibSig_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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
begin

sublocale CharElement: StoreCharAsElement_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
  by unfold_locales

sublocale CharArray: ArrayLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 CharElement.sizeA CharElement.storeA CharElement.undefstoreA
  by unfold_locales

end

locale StringLib_Operations = ArrayLibSig_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StringLib_Operations_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end



locale StringLib_Properties_Internal = ArrayLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  StringLib_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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



locale StringLib_Properties = ArrayLibSig arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  StringLib_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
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

sublocale retained?: StringLib_Properties_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  by unfold_locales

end

setup \<open>Sign.add_path "StringLibSig"\<close>

definition AsciiToZ :: "char \<Rightarrow> int" where
  "AsciiToZ c = int (of_char c :: nat)"

definition ZToAscii :: "int \<Rightarrow> char" where
  "ZToAscii z = char_of (nat (z mod 256))"

definition string_length :: "int list \<Rightarrow> int" where
  "string_length s = int (length s)"

definition c_string :: "int list \<Rightarrow> int list" where
  "c_string s = s@[0]"

definition valid_char :: "int \<Rightarrow> bool" where
  "valid_char z \<longleftrightarrow> 0 < z \<and> z < 256"

definition valid_string :: "int list \<Rightarrow> bool" where
  "valid_string s \<longleftrightarrow> list_all valid_char s"

definition StringLength :: "string \<Rightarrow> int" where
  "StringLength s = int (length s)"

fun StringToList_nat :: "string \<Rightarrow> nat \<Rightarrow> int list" where
  "StringToList_nat s 0 = []"
| "StringToList_nat [] (Suc n) = 0 # StringToList_nat [] n"
| "StringToList_nat (c#s) (Suc n) = AsciiToZ c # StringToList_nat s n"

definition StringToList :: "string \<Rightarrow> int \<Rightarrow> int list" where
  "StringToList s n = StringToList_nat s (nat n)"

fun ListToString :: "int list \<Rightarrow> string" where
  "ListToString [] = []"
| "ListToString (c#s) = ZToAscii c # ListToString s"

lemma ZToAscii_AsciiToZ: "ZToAscii (AsciiToZ c) = c"
proof -
  have range: "(of_char c::nat) < 256" by simp
  show ?thesis unfolding ZToAscii_def AsciiToZ_def
    using range by simp
qed

lemma ListToString_StringToList_nat_full:
  "ListToString (StringToList_nat s (length s)) = s"
  by (induction s; simp add: ZToAscii_AsciiToZ)

lemma ListToString_StringToList:
  "ListToString (StringToList s (StringLength s)) = s"
  unfolding StringToList_def StringLength_def
  by (simp add: ListToString_StringToList_nat_full)

definition valid_stringLit :: "string \<Rightarrow> bool" where
  "valid_stringLit s \<longleftrightarrow>
    valid_string (StringToList s (StringLength s))"

setup \<open>Sign.parent_path\<close>

context StringLib_Operations_Internal
begin

definition store_string :: "addr \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_string x s =(\<lceil>(StringLibSig.valid_string s)\<rceil>\<^sub>p) && (CharArray.full x (StringLibSig.string_length s+1) (StringLibSig.c_string s))"

definition store_stringLit :: "addr \<Rightarrow> string \<Rightarrow> 'm Model_L" where
  "store_stringLit x s =(\<lceil>(StringLibSig.valid_stringLit s)\<rceil>\<^sub>p) && (CharArray.full x (StringLibSig.StringLength s+1)
        (StringLibSig.StringToList s (StringLibSig.StringLength s+1)))"

end

text \<open>Source semantic limitation: GlobalStrings_split quantifies over invalid literals too.
The paired STRING_GLOBALS_COLLAPSE_DIAGNOSTIC proves that GlobalStrings is forced empty.
The contract is satisfiable by empty families; these are retained source laws, not a usable finite literal-pool implementation.\<close>

locale StringLibSig_Internal = StringLib_Properties_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv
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
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool" +
  fixes GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> 'm Model_L"
    and GlobalStrings_missing ::
      "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> 'm Model_L"
  assumes GlobalStrings_split:
      "GlobalStrings LitMap |-- (GlobalStrings_missing LitMap [s] \<star>\<^sub>p store_stringLit (LitMap s) s)"
    and GlobalStrings_merge:
      "(GlobalStrings_missing LitMap [s] \<star>\<^sub>p store_stringLit (LitMap s) s) |-- GlobalStrings LitMap"
    and GlobalStrings_missing_split:
      "s \<notin> set l \<Longrightarrow>
       (GlobalStrings_missing LitMap l |-- (GlobalStrings_missing LitMap (s#l) \<star>\<^sub>p store_stringLit (LitMap s) s))"
    and GlobalStrings_missing_merge:
      "(GlobalStrings_missing LitMap (s#l) \<star>\<^sub>p store_stringLit (LitMap s) s) |-- GlobalStrings_missing LitMap l"
    and GlobalStrings_split_existing:
      "(store_stringLit (LitMap s) s \<star>\<^sub>p GlobalStrings LitMap) |-- (store_stringLit (LitMap s) s \<star>\<^sub>p GlobalStrings_missing LitMap [s])"



locale StringLibSig = StringLib_Properties arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" +
  fixes GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> 'm Model_L"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> 'm Model_L"
  assumes GlobalStrings_split:
      "GlobalStrings LitMap |-- (GlobalStrings_missing LitMap [s] \<star>\<^sub>p store_stringLit (LitMap s) s)"
    and GlobalStrings_merge:
      "(GlobalStrings_missing LitMap [s] \<star>\<^sub>p store_stringLit (LitMap s) s) |-- GlobalStrings LitMap"
    and GlobalStrings_missing_split:
      "s \<notin> set l \<Longrightarrow>
       (GlobalStrings_missing LitMap l |-- (GlobalStrings_missing LitMap (s#l) \<star>\<^sub>p store_stringLit (LitMap s) s))"
    and GlobalStrings_missing_merge:
      "(GlobalStrings_missing LitMap (s#l) \<star>\<^sub>p store_stringLit (LitMap s) s) |-- GlobalStrings_missing LitMap l"
    and GlobalStrings_split_existing:
      "(store_stringLit (LitMap s) s \<star>\<^sub>p GlobalStrings LitMap) |-- (store_stringLit (LitMap s) s \<star>\<^sub>p GlobalStrings_missing LitMap [s])"
begin

sublocale retained?: StringLibSig_Internal
  arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes "(CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z)" "(CEndian_Operations.merge_short endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int endian_n_bytes_to_Z)" "(CEndian_Operations.merge_int64 endian_n_bytes_to_Z)" CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  by unfold_locales (fact GlobalStrings_split GlobalStrings_merge GlobalStrings_missing_split GlobalStrings_missing_merge GlobalStrings_split_existing)+

end

setup \<open>Sign.add_path "StringLibSig"\<close>

lemma c_string_Zlength:
  "int (length (c_string s)) = string_length s+1"
  by (simp add: c_string_def string_length_def)

lemma StringToList_nat_length:
  "length (StringToList_nat s n) = n"
proof (induction n arbitrary:s)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case by (cases s; simp add: Suc.IH)
qed

lemma StringToList_length:
  assumes "0 \<le> n"
  shows "int (length (StringToList s n)) = n"
  unfolding StringToList_def
  using StringToList_nat_length[of s "nat n"] assms by simp

lemma StringToList_c_length:
  "int (length (StringToList s (StringLength s+1))) = StringLength s+1"
  by (rule StringToList_length) (simp add: StringLength_def)

setup \<open>Sign.parent_path\<close>

context StringLib_Properties_Internal
begin

lemma string_char_array_split_support:
  assumes "0 \<le> i" "i < n"
  shows "(CharArray.full x n s) |-- ((store_char (x+i) (Znth i s 0)) \<star>\<^sub>p (CharArray.missing_i x i 0 n s))"
  using CharArray.full_split_to_missing_i[OF assms, of x s 0]
  by (simp add: CharElement.storeA_def cnote.sizeof_char)

lemma store_string_length:
  "(store_string x s) |-- (\<lceil>(int (length (StringLibSig.c_string s)) = StringLibSig.string_length s+1)\<rceil>\<^sub>p)"
  unfolding store_string_def derivable1_def andp_def coq_prop_def
  using StringLibSig.c_string_Zlength[of s] by auto

lemma store_stringLit_length:
  "(store_stringLit x s) |-- (\<lceil>(int (length (StringLibSig.StringToList s (StringLibSig.StringLength s+1))) = StringLibSig.StringLength s+1)\<rceil>\<^sub>p)"
  unfolding store_stringLit_def derivable1_def andp_def coq_prop_def
  using StringLibSig.StringToList_c_length[of s] by auto

lemma store_string_split_to_missing_i:
  assumes "0 \<le> i" "i < StringLibSig.string_length s+1"
  shows "(store_string x s) |-- ((store_char (x+i) (Znth i (StringLibSig.c_string s) 0)) \<star>\<^sub>p (CharArray.missing_i x i 0 (StringLibSig.string_length s+1) (StringLibSig.c_string s)))"
proof -
  have expose_array:
      "(store_string x s) |-- (CharArray.full x (StringLibSig.string_length s+1) (StringLibSig.c_string s))"
    unfolding store_string_def by (rule derivable1_andp_elim2)
  have split:
      "(CharArray.full x (StringLibSig.string_length s+1) (StringLibSig.c_string s)) |-- ((store_char (x+i) (Znth i (StringLibSig.c_string s) 0)) \<star>\<^sub>p (CharArray.missing_i x i 0 (StringLibSig.string_length s+1) (StringLibSig.c_string s)))"
    by (rule string_char_array_split_support[OF assms])
  show ?thesis by (rule derivable1_trans[OF expose_array split])
qed

lemma store_stringLit_split_to_missing_i:
  assumes "0 \<le> i" "i < StringLibSig.StringLength s+1"
  shows "(store_stringLit x s) |-- ((store_char (x+i) (Znth i (StringLibSig.StringToList s (StringLibSig.StringLength s+1)) 0)) \<star>\<^sub>p (CharArray.missing_i x i 0 (StringLibSig.StringLength s+1)
        (StringLibSig.StringToList s (StringLibSig.StringLength s+1))))"
proof -
  have expose_array:
      "(store_stringLit x s) |-- (CharArray.full x (StringLibSig.StringLength s+1)
          (StringLibSig.StringToList s (StringLibSig.StringLength s+1)))"
    unfolding store_stringLit_def by (rule derivable1_andp_elim2)
  have split:
      "(CharArray.full x (StringLibSig.StringLength s+1)
          (StringLibSig.StringToList s (StringLibSig.StringLength s+1))) |-- ((store_char (x+i) (Znth i (StringLibSig.StringToList s (StringLibSig.StringLength s+1)) 0)) \<star>\<^sub>p (CharArray.missing_i x i 0 (StringLibSig.StringLength s+1)
            (StringLibSig.StringToList s (StringLibSig.StringLength s+1))))"
    by (rule string_char_array_split_support[OF assms])
  show ?thesis by (rule derivable1_trans[OF expose_array split])
qed

end

setup \<open>Sign.add_path "StringLibSig"\<close>

lemma AsciiToZ_range: "0 \<le> AsciiToZ c \<and> AsciiToZ c < 256"
  unfolding AsciiToZ_def by simp

setup \<open>Sign.parent_path\<close>

end
