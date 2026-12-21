theory CommonAssertion
  imports
    "./CNotation"
    "./FloatLib"
    "./IntLib"
    "./Mem"
    "./Support/CommonAssertion_Rules"
    "./Support/CommonAssertion_Vector_Injection"
    "./Support/CommonAssertion_Subst"
    Unifysl.Facade
    AUXLib.ListLib
    "HOL-Eisbach.Eisbach"
begin

text \<open>Architecture-only fallback notation is separate from the generic
  storage rules. Each concrete Rules profile supplies its own four opaque
  operations; this locale imposes no layout or field-address assumptions.\<close>

locale ArchDefaultCEnv =
  fixes arch_ptr_size :: nat
    and default_variable_address :: "string \<Rightarrow> addr"
    and default_variable_type :: "string \<Rightarrow> c_object_type"
    and default_field_type :: "c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option"
    and default_field_address :: "addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option"
begin

definition CEnvInstance :: c_env where
  "CEnvInstance = \<lparr>
    cenv_ptr_size = int arch_ptr_size,
    cenv_sizeof_struct_type = (\<lambda>_. None),
    cenv_sizeof_union_type = (\<lambda>_. None),
    cenv_sizeof_enum_type = (\<lambda>_. None),
    cenv_sizeof_alias_type = (\<lambda>_. None),
    cenv_variable_address = default_variable_address,
    cenv_variable_type = default_variable_type,
    cenv_field_type = default_field_type,
    cenv_field_address = default_field_address \<rparr>"

end


locale BasePred_Operations = DerivedNamesSig join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool" +
  fixes mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"

locale BasePredSig = BasePred_Operations join is_unit mstore mstore_noninit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L" +
  assumes mstore_mstore_noninit:
      "mstore p v \<subseteq> mstore_noninit p"
    and mstore_eqm:
      "Byte.eqm v v' \<Longrightarrow> mstore p v \<subseteq> mstore p v'"
    and dup_mstore_noninit:
      "{m. \<exists>a b. join a b m \<and> a \<in> mstore_noninit p \<and> b \<in> mstore_noninit p} \<subseteq> {}"

locale SeparationLogicSig = BasePredSig join is_unit mstore mstore_noninit
    + demo932 join is_unit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"

definition aligned_2 :: "int \<Rightarrow> bool" where "aligned_2 x \<longleftrightarrow> x mod 2 = 0"

definition aligned_4 :: "int \<Rightarrow> bool" where "aligned_4 x \<longleftrightarrow> x mod 4 = 0"

definition aligned_8 :: "int \<Rightarrow> bool" where "aligned_8 x \<longleftrightarrow> x mod 8 = 0"

locale SimpleC_Store_Operations = BasePred_Operations join is_unit mstore mstore_noninit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L" +
  fixes addr_max_unsigned :: int

locale simple_c_separation_logic =
  SimpleC_Store_Operations join is_unit mstore mstore_noninit addr_max_unsigned +
  SeparationLogicSig join is_unit mstore mstore_noninit
  for join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and addr_max_unsigned :: int

locale SimpleC_Arch_Operations =
  CArch_Operations ptr_size ptr_align addr_max_unsigned +
  SimpleC_Store_Operations join is_unit mstore mstore_noninit addr_max_unsigned
  for ptr_size :: nat
    and ptr_align :: int
    and addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"

locale simple_c_arch_separation_logic =
  SimpleC_Arch_Operations ptr_size ptr_align addr_max_unsigned join is_unit mstore mstore_noninit +
  CArchSig ptr_size ptr_align addr_max_unsigned +
  SeparationLogicSig join is_unit mstore mstore_noninit
  for ptr_size :: nat
    and ptr_align :: int
    and addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"

locale DerivedPred_Operations_Internal =
  core?: SimpleC_Arch_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L" +
  fixes endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int ::
      "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 ::
      "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
       int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"

locale DerivedPredSig_Internal =
  DerivedPred_Operations_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
    endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 +
  laws?: simple_c_arch_separation_logic arch_ptr_size arch_ptr_align arch_addr_max_unsigned
    join is_unit mstore mstore_noninit +
  endian?: CEndianSig_Internal endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes
    endian_merge_short endian_merge_int endian_merge_int64
  for arch_ptr_size :: nat
    and arch_ptr_align :: int
    and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
    and endian_merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int ::
      "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"
    and endian_merge_int64 ::
      "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
       int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool"

locale simple_c_context = simple_c_separation_logic

context DerivedPred_Operations_Internal
begin

notation coq_prop ("\<lceil>_\<rceil>\<^sub>p" [0] 1000)

notation andp (infixl "&&" 65)

notation orp (infixr "||" 60)

notation sepcon (infixl "\<star>\<^sub>p" 65)

notation derivable1 (infix "|--" 70)

notation logic_equiv (infix "--||--" 70)

notation truep ("TT")

definition addr_max_unsigned :: int where "addr_max_unsigned = arch_addr_max_unsigned"

definition ptr_size :: nat where "ptr_size = arch_ptr_size"

definition ptr_align :: int where "ptr_align = arch_ptr_align"

definition ptr_size_Z :: int where "ptr_size_Z = CArch_Operations.ptr_size_Z arch_ptr_size"

definition ptr_width_Z :: int where "ptr_width_Z = CArch_Operations.ptr_width_Z arch_ptr_size"

definition aligned :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "aligned = CArch_Operations.aligned"

definition bytes_eqm :: "nat \<Rightarrow> int list \<Rightarrow> int list \<Rightarrow> bool" where
  "bytes_eqm = endian_bytes_eqm"

definition n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int" where
  "n_bytes_to_Z = endian_n_bytes_to_Z"

definition Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list" where
  "Z_to_n_bytes = endian_Z_to_n_bytes"

definition merge_n_bytes :: "nat \<Rightarrow> int list \<Rightarrow> int \<Rightarrow> bool" where
  "merge_n_bytes = endian_merge_n_bytes"

definition merge_short :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_short = endian_merge_short"

definition merge_int :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int = endian_merge_int"

definition merge_int64 ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
   int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "merge_int64 = endian_merge_int64"

end

definition vec1 :: "int \<Rightarrow> int list" where "vec1 a = [a]"

definition vec2 :: "int \<Rightarrow> int \<Rightarrow> int list" where
  "vec2 a b = [a,b]"

definition vec4 :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list" where
  "vec4 a b c d = [a,b,c,d]"

definition vec8 ::
  "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow>
   int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int list" where
  "vec8 a b c d e f g h = [a,b,c,d,e,f,g,h]"

context DerivedPredSig_Internal
begin

lemma ptr_size_pos: "0 < ptr_size_Z"
  using laws.ptr_size_pos
  by (simp only: ptr_size_Z_def CArch_Operations.ptr_size_Z_def)

lemma ptr_align_pos: "0 < ptr_align"
  using laws.ptr_align_pos by (simp only: ptr_align_def)

lemma ptr_aligned_aligned_4:
  assumes "4 dvd ptr_align" "aligned ptr_align x"
  shows "x mod 4 = 0"
  using assms unfolding aligned_def CArch_Operations.aligned_def
  by (meson dvd_trans dvd_eq_mod_eq_0)

lemma addr_max_unsigned_nonneg: "0 \<le> addr_max_unsigned"
  using laws.addr_max_unsigned_nonneg by (simp only: addr_max_unsigned_def)

lemma addr_max_unsigned_fits_ptr: "addr_max_unsigned < 2 ^ (8 * ptr_size)"
  using laws.addr_max_unsigned_fits_ptr
  by (simp only: addr_max_unsigned_def ptr_size_def)

lemma eqm_bytes_to_Z_eq:
  "vector_wf n v1 \<Longrightarrow> vector_wf n v2 \<Longrightarrow>
   bytes_eqm n v1 v2 \<Longrightarrow> n_bytes_to_Z n v1 = n_bytes_to_Z n v2"
  unfolding bytes_eqm_def n_bytes_to_Z_def
  by (rule endian.eqm_bytes_to_Z_eq; assumption)

lemma Z_to_n_bytes_to_Z:
  "n_bytes_to_Z n (Z_to_n_bytes v n) = v mod (2 ^ (8*n))"
  unfolding n_bytes_to_Z_def Z_to_n_bytes_def
  by (rule endian.Z_to_n_bytes_to_Z)

lemma merge_n_bytes_self:
  "vector_wf n v \<Longrightarrow> merge_n_bytes n v (n_bytes_to_Z n v)"
  unfolding merge_n_bytes_def n_bytes_to_Z_def
  by (rule endian.merge_n_bytes_self; assumption)

lemma merge_byte_equiv_merge_n_bytes:
  "Byte.eqm x y \<longleftrightarrow> merge_n_bytes 1 [x] y"
  unfolding merge_n_bytes_def by (rule endian.merge_byte_equiv_merge_n_bytes)

lemma merge_short_equiv_merge_n_bytes:
  "merge_short x1 x2 y \<longleftrightarrow> merge_n_bytes 2 [x1,x2] y"
  unfolding merge_short_def merge_n_bytes_def
  by (rule endian.merge_short_equiv_merge_n_bytes)

lemma merge_int_equiv_merge_n_bytes:
  "merge_int x1 x2 x3 x4 y \<longleftrightarrow> merge_n_bytes 4 [x1,x2,x3,x4] y"
  unfolding merge_int_def merge_n_bytes_def
  by (rule endian.merge_int_equiv_merge_n_bytes)

lemma merge_int64_equiv_merge_n_bytes:
  "merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 y \<longleftrightarrow>
   merge_n_bytes 8 [x1,x2,x3,x4,x5,x6,x7,x8] y"
  unfolding merge_int64_def merge_n_bytes_def
  by (rule endian.merge_int64_equiv_merge_n_bytes)

lemma merge_short_eqm:
  "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
   merge_short x1 x2 v \<Longrightarrow> merge_short y1 y2 v"
  unfolding merge_short_def by (rule endian.merge_short_eqm; assumption)

lemma merge_int_eqm:
  "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
   Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
   merge_int x1 x2 x3 x4 v \<Longrightarrow> merge_int y1 y2 y3 y4 v"
  unfolding merge_int_def by (rule endian.merge_int_eqm; assumption)

lemma merge_int64_eqm:
  "Byte.eqm x1 y1 \<Longrightarrow> Byte.eqm x2 y2 \<Longrightarrow>
   Byte.eqm x3 y3 \<Longrightarrow> Byte.eqm x4 y4 \<Longrightarrow>
   Byte.eqm x5 y5 \<Longrightarrow> Byte.eqm x6 y6 \<Longrightarrow>
   Byte.eqm x7 y7 \<Longrightarrow> Byte.eqm x8 y8 \<Longrightarrow>
   merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<Longrightarrow>
   merge_int64 y1 y2 y3 y4 y5 y6 y7 y8 v"
  unfolding merge_int64_def by (rule endian.merge_int64_eqm; assumption)

lemma merge_short_value_eqm:
  "v mod 2^16 = v' mod 2^16 \<Longrightarrow>
   merge_short x1 x2 v \<Longrightarrow> merge_short x1 x2 v'"
  unfolding merge_short_def by (rule endian.merge_short_value_eqm; assumption)

lemma merge_int_value_eqm:
  "v mod 2^32 = v' mod 2^32 \<Longrightarrow>
   merge_int x1 x2 x3 x4 v \<Longrightarrow> merge_int x1 x2 x3 x4 v'"
  unfolding merge_int_def by (rule endian.merge_int_value_eqm; assumption)

lemma merge_int64_value_eqm:
  "v mod 2^64 = v' mod 2^64 \<Longrightarrow>
   merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v \<Longrightarrow>
   merge_int64 x1 x2 x3 x4 x5 x6 x7 x8 v'"
  unfolding merge_int64_def by (rule endian.merge_int64_value_eqm; assumption)

end

context DerivedPred_Operations_Internal
begin

definition valid_addr_range :: "int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_addr_range p len = CArch_Operations.valid_addr_range arch_addr_max_unsigned p len"

definition valid_object :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "valid_object p len alignment = CArch_Operations.valid_object arch_addr_max_unsigned p len alignment"

end

context SimpleC_Store_Operations
begin

definition isvalidptr_char :: "int \<Rightarrow> bool" where
  "isvalidptr_char x \<longleftrightarrow> 0 \<le> x \<and> x \<le> addr_max_unsigned"

definition isvalidptr_short :: "int \<Rightarrow> bool" where
  "isvalidptr_short x \<longleftrightarrow> 0 \<le> x \<and> x+1 \<le> addr_max_unsigned \<and> aligned_2 x"

definition isvalidptr_int :: "int \<Rightarrow> bool" where
  "isvalidptr_int x \<longleftrightarrow> 0 \<le> x \<and> x+3 \<le> addr_max_unsigned \<and> aligned_4 x"

definition isvalidptr_int64 :: "int \<Rightarrow> bool" where
  "isvalidptr_int64 x \<longleftrightarrow> 0 \<le> x \<and> x+7 \<le> addr_max_unsigned \<and> aligned_4 x"

definition isvalidptr_int128 :: "int \<Rightarrow> bool" where
  "isvalidptr_int128 x \<longleftrightarrow> 0 \<le> x \<and> x+15 \<le> addr_max_unsigned \<and> aligned_4 x"

definition isvalidptr_float :: "int \<Rightarrow> bool" where
  "isvalidptr_float x \<longleftrightarrow> 0 \<le> x \<and> x+3 \<le> addr_max_unsigned \<and> aligned_4 x"

definition isvalidptr_double :: "int \<Rightarrow> bool" where
  "isvalidptr_double x \<longleftrightarrow> 0 \<le> x \<and> x+7 \<le> addr_max_unsigned \<and> aligned_8 x"

definition isvalidptr_long_double :: "int \<Rightarrow> bool" where
  "isvalidptr_long_double x \<longleftrightarrow> 0 \<le> x \<and> x+15 \<le> addr_max_unsigned \<and> aligned_8 x"

end

context SimpleC_Arch_Operations
begin

definition isvalidptr :: "addr \<Rightarrow> bool" where
  "isvalidptr x \<longleftrightarrow>
    0 \<le> x \<and> x + int ptr_size - 1 \<le> addr_max_unsigned \<and>
    x mod ptr_align = 0"

end

context DerivedPred_Operations_Internal
begin

definition valid_ptr_value :: "int \<Rightarrow> bool" where
  "valid_ptr_value v \<longleftrightarrow> 0 \<le> v \<and> v \<le> addr_max_unsigned"

end

context SimpleC_Store_Operations
begin

definition store_byte :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_byte = mstore"

end

context DerivedPred_Operations_Internal
begin

definition store_2byte :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_2byte x v = exp (\<lambda>z1. exp (\<lambda>z2.
    ((\<lceil>(merge_short z1 z2 v)\<rceil>\<^sub>p) && ((store_byte x z1) \<star>\<^sub>p (store_byte (x+1) z2)))))"

definition store_4byte :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_4byte x v = exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    ((\<lceil>(merge_int z1 z2 z3 z4 v)\<rceil>\<^sub>p) && ((store_byte x z1) \<star>\<^sub>p ((store_byte (x+1) z2) \<star>\<^sub>p ((store_byte (x+2) z3) \<star>\<^sub>p (store_byte (x+3) z4)))))))))"

definition store_8byte :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_8byte x v = exp (\<lambda>z1. exp (\<lambda>z2. exp (\<lambda>z3. exp (\<lambda>z4.
    exp (\<lambda>z5. exp (\<lambda>z6. exp (\<lambda>z7. exp (\<lambda>z8.
      ((\<lceil>(merge_int64 z1 z2 z3 z4 z5 z6 z7 z8 v)\<rceil>\<^sub>p) && ((store_byte x z1) \<star>\<^sub>p ((store_byte (x+1) z2) \<star>\<^sub>p ((store_byte (x+2) z3) \<star>\<^sub>p ((store_byte (x+3) z4) \<star>\<^sub>p ((store_byte (x+4) z5) \<star>\<^sub>p ((store_byte (x+5) z6) \<star>\<^sub>p ((store_byte (x+6) z7) \<star>\<^sub>p (store_byte (x+7) z8)))))))))))))))))"

end

context SimpleC_Store_Operations
begin

fun store_bytes :: "addr \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> 'm Model_L" where
  "store_bytes x 0 bs = (if bs = [] then emp else (\<lceil>False\<rceil>\<^sub>p))"
| "store_bytes x (Suc n) [] =\<lceil>False\<rceil>\<^sub>p"
| "store_bytes x (Suc n) (b # bs) =
     mstore x b \<star>\<^sub>p store_bytes (x + 1) n bs"

end

context DerivedPred_Operations_Internal
begin

definition store_bytes_Z :: "addr \<Rightarrow> nat \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_bytes_Z x n v = exp (\<lambda>bs :: int list.
    \<lceil>vector_wf n bs \<and> merge_n_bytes n bs v\<rceil>\<^sub>p && store_bytes x n bs)"

definition store_16byte :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_16byte x v = exp (\<lambda>bs :: int list.
    ((\<lceil>(vector_wf 16 bs \<and> merge_n_bytes 16 bs v)\<rceil>\<^sub>p) && (store_bytes x 16 bs)))"

end

context SimpleC_Store_Operations
begin

definition store_byte_noninit :: "addr \<Rightarrow> 'm Model_L" where
  "store_byte_noninit = mstore_noninit"

definition store_2byte_noninit :: "addr \<Rightarrow> 'm Model_L" where
  "store_2byte_noninit x =(store_byte_noninit x) \<star>\<^sub>p (store_byte_noninit (x+1))"

definition store_4byte_noninit :: "addr \<Rightarrow> 'm Model_L" where
  "store_4byte_noninit x =(store_byte_noninit x) \<star>\<^sub>p ((store_byte_noninit (x+1)) \<star>\<^sub>p ((store_byte_noninit (x+2)) \<star>\<^sub>p (store_byte_noninit (x+3))))"

definition store_8byte_noninit :: "addr \<Rightarrow> 'm Model_L" where
  "store_8byte_noninit x =(store_byte_noninit x) \<star>\<^sub>p ((store_byte_noninit (x+1)) \<star>\<^sub>p ((store_byte_noninit (x+2)) \<star>\<^sub>p ((store_byte_noninit (x+3)) \<star>\<^sub>p ((store_byte_noninit (x+4)) \<star>\<^sub>p ((store_byte_noninit (x+5)) \<star>\<^sub>p ((store_byte_noninit (x+6)) \<star>\<^sub>p (store_byte_noninit (x+7))))))))"

fun store_bytes_noninit :: "addr \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "store_bytes_noninit x 0 = emp"
| "store_bytes_noninit x (Suc n) = mstore_noninit x \<star>\<^sub>p store_bytes_noninit (x + 1) n"

definition store_16byte_noninit :: "addr \<Rightarrow> 'm Model_L" where
  "store_16byte_noninit x = store_bytes_noninit x 16"

definition store_char :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_char x v = \<lceil>isvalidptr_char x \<and> v \<le> Byte.max_signed \<and> Byte.min_signed \<le> v\<rceil>\<^sub>p && store_byte x v"

definition undef_store_char :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_char x = \<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_byte_noninit x"

definition store_uchar :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_uchar x v = \<lceil>isvalidptr_char x \<and> 0 \<le> v \<and> v \<le> 255\<rceil>\<^sub>p && store_byte x v"

definition undef_store_uchar :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_uchar x = \<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_byte_noninit x"

definition store_bool :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_bool x v =
    \<lceil>isvalidptr_char x \<and> (v = 0 \<or> v = 1)\<rceil>\<^sub>p &&
      store_byte x v"

definition undef_store_bool :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_bool x =
    \<lceil>isvalidptr_char x\<rceil>\<^sub>p && store_byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_short :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_short x v =
    \<lceil>isvalidptr_short x \<and> v \<le> 32767 \<and> -32768 \<le> v\<rceil>\<^sub>p &&
      store_2byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_short :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_short x = \<lceil>isvalidptr_short x\<rceil>\<^sub>p && store_2byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_ushort :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_ushort x v =
    \<lceil>isvalidptr_short x \<and> 0 \<le> v \<and> v \<le> 65535\<rceil>\<^sub>p &&
      store_2byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_ushort :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_ushort x = \<lceil>isvalidptr_short x\<rceil>\<^sub>p && store_2byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_int :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_int x v =
    \<lceil>isvalidptr_int x \<and>
      v \<le> Int.max_signed \<and> Int.min_signed \<le> v\<rceil>\<^sub>p && store_4byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_int :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_int x = \<lceil>isvalidptr_int x\<rceil>\<^sub>p && store_4byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_uint :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_uint x v =
    \<lceil>isvalidptr_int x \<and>
      0 \<le> v \<and> v \<le> Int.max_unsigned\<rceil>\<^sub>p && store_4byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_uint :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_uint x = \<lceil>isvalidptr_int x\<rceil>\<^sub>p && store_4byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_int64 :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_int64 x v =
    \<lceil>isvalidptr_int64 x \<and>
      v \<le> Int64.max_signed \<and> Int64.min_signed \<le> v\<rceil>\<^sub>p && store_8byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_int64 :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_int64 x = \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p && store_8byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_uint64 :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_uint64 x v =
    \<lceil>isvalidptr_int64 x \<and>
      0 \<le> v \<and> v \<le> Int64.max_unsigned\<rceil>\<^sub>p && store_8byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_uint64 :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_uint64 x = \<lceil>isvalidptr_int64 x\<rceil>\<^sub>p && store_8byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_int128 :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_int128 x v =
    \<lceil>isvalidptr_int128 x \<and>
      v \<le> Int128.max_signed \<and> Int128.min_signed \<le> v\<rceil>\<^sub>p && store_16byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_int128 :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_int128 x = \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p && store_16byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_uint128 :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_uint128 x v =
    \<lceil>isvalidptr_int128 x \<and>
      0 \<le> v \<and> v \<le> Int128.max_unsigned\<rceil>\<^sub>p && store_16byte x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_uint128 :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_uint128 x = \<lceil>isvalidptr_int128 x\<rceil>\<^sub>p && store_16byte_noninit x"

end

context DerivedPred_Operations_Internal
begin

definition store_float :: "addr \<Rightarrow> fp32 \<Rightarrow> 'm Model_L" where
  "store_float x v = (case bits_of_float_value v of
      Some z \<Rightarrow>
        \<lceil>isvalidptr_float x \<and>
          0 \<le> z \<and> z \<le> Int.max_unsigned\<rceil>\<^sub>p && store_4byte x z
    | None \<Rightarrow> \<lceil>False\<rceil>\<^sub>p)"

definition store_double :: "addr \<Rightarrow> fp64 \<Rightarrow> 'm Model_L" where
  "store_double x v = (case bits_of_double_value v of
      Some z \<Rightarrow>
        \<lceil>isvalidptr_double x \<and>
          0 \<le> z \<and> z \<le> Int64.max_unsigned\<rceil>\<^sub>p && store_8byte x z
    | None \<Rightarrow> \<lceil>False\<rceil>\<^sub>p)"

definition store_long_double :: "addr \<Rightarrow> fp128 \<Rightarrow> 'm Model_L" where
  "store_long_double x v = (case bits_of_long_double_value v of
      Some z \<Rightarrow>
        \<lceil>isvalidptr_long_double x \<and>
          0 \<le> z \<and> z \<le> max_unsigned_128\<rceil>\<^sub>p && store_16byte x z
    | None \<Rightarrow> \<lceil>False\<rceil>\<^sub>p)"

definition store_finite_float :: "addr \<Rightarrow> fp32 \<Rightarrow> 'm Model_L" where
  "store_finite_float x v = \<lceil>fp32_isFinite v\<rceil>\<^sub>p && store_float x v"

definition store_finite_double :: "addr \<Rightarrow> fp64 \<Rightarrow> 'm Model_L" where
  "store_finite_double x v = \<lceil>fp64_isFinite v\<rceil>\<^sub>p && store_double x v"

definition store_finite_long_double :: "addr \<Rightarrow> fp128 \<Rightarrow> 'm Model_L" where
  "store_finite_long_double x v =
    \<lceil>fp128_isFinite v\<rceil>\<^sub>p && store_long_double x v"

end

context SimpleC_Store_Operations
begin

definition undef_store_float :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_float x = \<lceil>isvalidptr_float x\<rceil>\<^sub>p && store_4byte_noninit x"

definition undef_store_double :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_double x = \<lceil>isvalidptr_double x\<rceil>\<^sub>p && store_8byte_noninit x"

definition undef_store_long_double :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_long_double x =
    \<lceil>isvalidptr_long_double x\<rceil>\<^sub>p && store_16byte_noninit x"

definition undef_store_finite_float :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_finite_float = undef_store_float"

definition undef_store_finite_double :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_finite_double = undef_store_double"

definition undef_store_finite_long_double :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_finite_long_double = undef_store_long_double"

end

context DerivedPred_Operations_Internal
begin

definition store_ptr :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_ptr x v = \<lceil>isvalidptr x \<and> valid_ptr_value v\<rceil>\<^sub>p &&
    store_bytes_Z x ptr_size v"

end

text \<open>Generic integer stores mirror the Rocq/Lean source operations.
  Coqlib.zpow retains the source zero result for negative exponents, including
  the signed zero-byte boundary. Existing scalar definitions are unchanged.\<close>

definition valid_signed_value :: "nat \<Rightarrow> int \<Rightarrow> bool" where
  "valid_signed_value n v \<longleftrightarrow>
    - Coqlib.zpow 2 (8 * int n - 1) \<le> v \<and> v < Coqlib.zpow 2 (8 * int n - 1)"

definition valid_unsigned_value :: "nat \<Rightarrow> int \<Rightarrow> bool" where
  "valid_unsigned_value n v \<longleftrightarrow> 0 \<le> v \<and> v < Coqlib.zpow 2 (8 * int n)"

context DerivedPred_Operations_Internal
begin

definition store_integer :: "nat \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_integer n alignment p v =
    \<lceil>valid_object p (int n) alignment \<and> valid_signed_value n v\<rceil>\<^sub>p &&
      store_bytes_Z p n v"

definition store_uinteger :: "nat \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_uinteger n alignment p v =
    \<lceil>valid_object p (int n) alignment \<and> valid_unsigned_value n v\<rceil>\<^sub>p &&
      store_bytes_Z p n v"

definition undef_store_integer :: "nat \<Rightarrow> int \<Rightarrow> addr \<Rightarrow> 'm Model_L" where
  "undef_store_integer n alignment p =
    \<lceil>valid_object p (int n) alignment\<rceil>\<^sub>p && store_bytes_noninit p n"

end

context SimpleC_Arch_Operations
begin

definition undef_store_ptr :: "addr \<Rightarrow> 'm Model_L" where
  "undef_store_ptr x = \<lceil>isvalidptr x\<rceil>\<^sub>p && store_bytes_noninit x ptr_size"

end

context SimpleC_Store_Operations
begin

definition Invalid_store :: "addr \<Rightarrow> 'a \<Rightarrow> 'm Model_L" where
  "Invalid_store _ _ = \<lceil>False\<rceil>\<^sub>p"

definition Invalid_undef_store :: "addr \<Rightarrow> 'm Model_L" where
  "Invalid_undef_store _ = \<lceil>False\<rceil>\<^sub>p"

definition dup_data_at_error :: "addr \<Rightarrow> 'm Model_L" where
  "dup_data_at_error x = \<lceil>False\<rceil>\<^sub>p"

definition dup_data_at_error_prop :: bool where
  "dup_data_at_error_prop \<longleftrightarrow> True"

fun indexed_seg ::
  "(int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "indexed_seg P lo hi [] =(\<lceil>(lo=hi)\<rceil>\<^sub>p) && emp"
| "indexed_seg P lo hi (a#l) =(P lo a) \<star>\<^sub>p (indexed_seg P (lo+1) hi l)"

abbreviation store_array_rec ::
  "(addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "store_array_rec storeA x lo hi l \<equiv> indexed_seg (storeA x) lo hi l"

lemma store_array_rec_simps [simp]:
  "indexed_seg P lo hi [] =(\<lceil>(lo=hi)\<rceil>\<^sub>p) && emp"
  "indexed_seg P lo hi (a#l) =(P lo a) \<star>\<^sub>p (indexed_seg P (lo+1) hi l)"
  by (simp_all add: andp_def coq_prop_def)


fun indexed_missing_i ::
  "(int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "indexed_missing_i P i lo hi [] =\<lceil>False\<rceil>\<^sub>p"
| "indexed_missing_i P i lo hi (a#l) =((\<lceil>(i=lo)\<rceil>\<^sub>p) && (indexed_seg P (lo+1) hi l)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((P lo a) \<star>\<^sub>p (indexed_missing_i P i (lo+1) hi l)))"

abbreviation store_array_missing_i_rec ::
  "(addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "store_array_missing_i_rec storeA x i lo hi l \<equiv> indexed_missing_i (storeA x) i lo hi l"

lemma store_array_missing_i_rec_simps [simp]:
  "indexed_missing_i P i lo hi [] =\<lceil>False\<rceil>\<^sub>p"
  "indexed_missing_i P i lo hi (a#l) =((\<lceil>(i=lo)\<rceil>\<^sub>p) && (indexed_seg P (lo+1) hi l)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((P lo a) \<star>\<^sub>p (indexed_missing_i P i (lo+1) hi l)))"
  by simp_all


definition indexed_full :: "(int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "indexed_full P n xs = indexed_seg P 0 n xs"

abbreviation store_array ::
  "(addr \<Rightarrow> int \<Rightarrow> 'a \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> 'a list \<Rightarrow> 'm Model_L" where
  "store_array storeA x n l \<equiv> indexed_full (storeA x) n l"

lemma store_array_def: "indexed_full P n l = indexed_seg P 0 n l"
  by (simp only: indexed_full_def)

fun indexed_undef_seg ::
  "(int \<Rightarrow> 'm Model_L) \<Rightarrow>
    int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "indexed_undef_seg P lo hi 0 =(\<lceil>(lo=hi)\<rceil>\<^sub>p) && emp"
| "indexed_undef_seg P lo hi (Suc n) =(P lo) \<star>\<^sub>p (indexed_undef_seg P (lo+1) hi n)"

abbreviation store_undef_array_rec ::
  "(addr \<Rightarrow> int \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "store_undef_array_rec storeA x lo hi n \<equiv> indexed_undef_seg (storeA x) lo hi n"

lemma store_undef_array_rec_simps [simp]:
  "indexed_undef_seg P lo hi 0 =(\<lceil>(lo=hi)\<rceil>\<^sub>p) && emp"
  "indexed_undef_seg P lo hi (Suc n) =(P lo) \<star>\<^sub>p (indexed_undef_seg P (lo+1) hi n)"
  by simp_all


fun indexed_undef_missing_i ::
  "(int \<Rightarrow> 'm Model_L) \<Rightarrow>
    int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "indexed_undef_missing_i P i lo hi 0 =\<lceil>False\<rceil>\<^sub>p"
| "indexed_undef_missing_i P i lo hi (Suc n) =((\<lceil>(i=lo)\<rceil>\<^sub>p) && (indexed_undef_seg P (lo+1) hi n)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((P lo) \<star>\<^sub>p (indexed_undef_missing_i P i (lo+1) hi n)))"

abbreviation store_undef_array_missing_i_rec ::
  "(addr \<Rightarrow> int \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> nat \<Rightarrow> 'm Model_L" where
  "store_undef_array_missing_i_rec storeA x i lo hi n \<equiv> indexed_undef_missing_i (storeA x) i lo hi n"

lemma store_undef_array_missing_i_rec_simps [simp]:
  "indexed_undef_missing_i P i lo hi 0 =\<lceil>False\<rceil>\<^sub>p"
  "indexed_undef_missing_i P i lo hi (Suc n) =((\<lceil>(i=lo)\<rceil>\<^sub>p) && (indexed_undef_seg P (lo+1) hi n)) || ((\<lceil>(i>lo)\<rceil>\<^sub>p) && ((P lo) \<star>\<^sub>p (indexed_undef_missing_i P i (lo+1) hi n)))"
  by simp_all


definition indexed_undef_full :: "(int \<Rightarrow> 'm Model_L) \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "indexed_undef_full P n = indexed_undef_seg P 0 n (nat n)"

abbreviation store_undef_array ::
  "(addr \<Rightarrow> int \<Rightarrow> 'm Model_L) \<Rightarrow>
    addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "store_undef_array storeA x n \<equiv> indexed_undef_full (storeA x) n"

lemma store_undef_array_def:
  "indexed_undef_full P n = indexed_undef_seg P 0 n (nat n)"
  by (simp only: indexed_undef_full_def)


fun store_align4_list :: "addr list \<Rightarrow> 'm Model_L" where
  "store_align4_list [] = emp"
| "store_align4_list (x # xs) = \<lceil>isvalidptr_int x\<rceil>\<^sub>p &&
     (store_4byte_noninit x \<star>\<^sub>p store_align4_list xs)"

definition store_align4_n :: "int \<Rightarrow> 'm Model_L" where
  "store_align4_n n = exp (\<lambda>xs :: int list.
     \<lceil>Zlength xs = n \<and> interval_list 3 0 addr_max_unsigned xs\<rceil>\<^sub>p &&
       store_align4_list xs)"

fun store_align_list :: "addr list \<Rightarrow> 'm Model_L" where
  "store_align_list [] = emp"
| "store_align_list (x # xs) = \<lceil>isvalidptr_char x\<rceil>\<^sub>p && (store_byte_noninit x \<star>\<^sub>p store_align_list xs)"

definition store_align_n :: "int \<Rightarrow> 'm Model_L" where
  "store_align_n n = exp (\<lambda>xs :: int list.
     \<lceil>Zlength xs = n \<and> interval_list 0 0 addr_max_unsigned xs\<rceil>\<^sub>p &&
       store_align_list xs)"

end

datatype (plugins del: "quickcheck") front_end_type_value =
    FETV_Z int
  | FETV_float fp32
  | FETV_double fp64
  | FETV_long_double fp128

context DerivedPred_Operations_Internal
begin

definition typed_poly_store ::
  "front_end_type \<Rightarrow> addr \<Rightarrow> front_end_type_value \<Rightarrow> 'm Model_L" where
  "typed_poly_store ty x stored_value = (case (ty, stored_value) of
      (FET_bool, FETV_Z z) \<Rightarrow> store_bool x z
    | (FET_int, FETV_Z z) \<Rightarrow> store_int x z
    | (FET_char, FETV_Z z) \<Rightarrow> store_char x z
    | (FET_int64, FETV_Z z) \<Rightarrow> store_int64 x z
    | (FET_short, FETV_Z z) \<Rightarrow> store_short x z
    | (FET_uint, FETV_Z z) \<Rightarrow> store_uint x z
    | (FET_uchar, FETV_Z z) \<Rightarrow> store_uchar x z
    | (FET_uint64, FETV_Z z) \<Rightarrow> store_uint64 x z
    | (FET_int128, FETV_Z z) \<Rightarrow> store_int128 x z
    | (FET_uint128, FETV_Z z) \<Rightarrow> store_uint128 x z
    | (FET_ushort, FETV_Z z) \<Rightarrow> store_ushort x z
    | (FET_float, FETV_float v) \<Rightarrow> store_float x v
    | (FET_double, FETV_double v) \<Rightarrow> store_double x v
    | (FET_long_double, FETV_long_double v) \<Rightarrow> store_long_double x v
    | (FET_ptr, FETV_Z z) \<Rightarrow> store_ptr x z
    | _ \<Rightarrow> \<lceil>False\<rceil>\<^sub>p)"

definition poly_store :: "front_end_type \<Rightarrow> addr \<Rightarrow> int \<Rightarrow> 'm Model_L" where
  "poly_store ty x v = (case ty of
      FET_bool \<Rightarrow> store_bool x v
    | FET_int \<Rightarrow> store_int x v
    | FET_char \<Rightarrow> store_char x v
    | FET_int64 \<Rightarrow> store_int64 x v
    | FET_short \<Rightarrow> store_short x v
    | FET_uint \<Rightarrow> store_uint x v
    | FET_uchar \<Rightarrow> store_uchar x v
    | FET_uint64 \<Rightarrow> store_uint64 x v
    | FET_ushort \<Rightarrow> store_ushort x v
    | FET_int128 \<Rightarrow> store_int128 x v
    | FET_uint128 \<Rightarrow> store_uint128 x v
    | FET_float \<Rightarrow> store_float x (fp32_of_bits v)
    | FET_double \<Rightarrow> store_double x (fp64_of_bits v)
    | FET_long_double \<Rightarrow> store_long_double x (fp128_of_bits v)
    | FET_ptr \<Rightarrow> store_ptr x v
    | _ \<Rightarrow> Invalid_store x v)"

end

context SimpleC_Arch_Operations
begin

definition poly_undef_store :: "front_end_type \<Rightarrow> addr \<Rightarrow> 'm Model_L" where
  "poly_undef_store ty x = (case ty of
      FET_bool \<Rightarrow> undef_store_bool x
    | FET_int \<Rightarrow> undef_store_int x
    | FET_char \<Rightarrow> undef_store_char x
    | FET_int64 \<Rightarrow> undef_store_int64 x
    | FET_short \<Rightarrow> undef_store_short x
    | FET_uint \<Rightarrow> undef_store_uint x
    | FET_uchar \<Rightarrow> undef_store_uchar x
    | FET_uint64 \<Rightarrow> undef_store_uint64 x
    | FET_ushort \<Rightarrow> undef_store_ushort x
    | FET_int128 \<Rightarrow> undef_store_int128 x
    | FET_uint128 \<Rightarrow> undef_store_uint128 x
    | FET_float \<Rightarrow> undef_store_float x
    | FET_double \<Rightarrow> undef_store_double x
    | FET_long_double \<Rightarrow> undef_store_long_double x
    | FET_ptr \<Rightarrow> undef_store_ptr x
    | _ \<Rightarrow> Invalid_undef_store x)"

end

context simple_c_separation_logic
begin

lemma coq_prop_andp_left:
  assumes "P \<Longrightarrow> Q |-- R"
  shows "\<lceil>P\<rceil>\<^sub>p && Q |-- R"
  using assms unfolding derivable1_def andp_def coq_prop_def by blast

lemma coq_prop_andp_right:
  assumes "R |-- Q" "P"
  shows "R |-- \<lceil>P\<rceil>\<^sub>p && Q"
  using assms unfolding derivable1_def andp_def coq_prop_def by blast

lemma coq_prop_imply:
  "(P \<Longrightarrow> Q) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p |-- \<lceil>Q\<rceil>\<^sub>p"
  unfolding derivable1_def coq_prop_def by blast

lemma coq_prop_False_left:
  "(P \<Longrightarrow> False) \<Longrightarrow> \<lceil>P\<rceil>\<^sub>p |-- Q"
  unfolding derivable1_def coq_prop_def by blast

lemma orp_sepcon_left:
  "(P || Q) \<star>\<^sub>p R |-- (P \<star>\<^sub>p R) || (Q \<star>\<^sub>p R)"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma orp_sepcon_right:
  "P \<star>\<^sub>p (Q || R) |-- (P \<star>\<^sub>p Q) || (P \<star>\<^sub>p R)"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma orp_sepcon_left':
  "(P \<star>\<^sub>p R) || (Q \<star>\<^sub>p R) |-- (P || Q) \<star>\<^sub>p R"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma orp_sepcon_right':
  "(P \<star>\<^sub>p Q) || (P \<star>\<^sub>p R) |-- P \<star>\<^sub>p (Q || R)"
  unfolding derivable1_def sepcon_def orp_def by blast

lemma orp_sepcon_left_equiv:
  "(P || Q) \<star>\<^sub>p R --||-- (P \<star>\<^sub>p R) || (Q \<star>\<^sub>p R)"
  using orp_sepcon_left orp_sepcon_left'
  unfolding logic_equiv_def by blast

lemma orp_sepcon_right_equiv:
  "P \<star>\<^sub>p (Q || R) --||-- (P \<star>\<^sub>p Q) || (P \<star>\<^sub>p R)"
  using orp_sepcon_right orp_sepcon_right'
  unfolding logic_equiv_def by blast

lemma exp_right_exists:
  "(\<exists>x. P |-- Q x) \<Longrightarrow> P |-- exp Q"
  unfolding derivable1_def exp_def by blast

lemma derivable1_imp:
  "P |-- Q \<Longrightarrow> m \<in> P \<Longrightarrow> m \<in> Q"
  unfolding derivable1_def by blast

lemma derivable1_andp_mono:
  "x1 |-- x2 \<Longrightarrow> y1 |-- y2 \<Longrightarrow> x1 && y1 |-- x2 && y2"
  unfolding derivable1_def andp_def by blast

lemma ex_logic_equiv_andp:
  "((exp P) && Q) --||-- exp (\<lambda>x. ((P x) && Q))"
  unfolding logic_equiv_def derivable1_def andp_def exp_def by blast

lemma wand_equiv:
  "P --||-- P' \<Longrightarrow> Q --||-- Q' \<Longrightarrow> (P -\<star>\<^sub>p Q) --||-- (P' -\<star>\<^sub>p Q')"
  unfolding logic_equiv_def derivable1_def wand_def by blast

lemma ex_logic_equiv_sepcon:
  "((exp P) \<star>\<^sub>p Q) --||-- exp (\<lambda>x. ((P x) \<star>\<^sub>p Q))"
  unfolding logic_equiv_def derivable1_def sepcon_def exp_def by blast

lemma prop_add_left:
  "P |-- \<lceil>Q\<rceil>\<^sub>p \<Longrightarrow> P --||-- \<lceil>Q\<rceil>\<^sub>p && P"
  unfolding logic_equiv_def derivable1_def coq_prop_def andp_def by blast

lemma truep_andp_left_equiv:
  "TT && P --||-- P"
  unfolding logic_equiv_def derivable1_def truep_def andp_def by blast

lemma truep_andp_right_equiv:
  "P && TT --||-- P"
  unfolding logic_equiv_def derivable1_def truep_def andp_def by blast

lemma sepcon_emp_equiv:
  "P \<star>\<^sub>p emp --||-- P"
  by (rule logic_equiv_sepcon_emp)

lemma sepcon_cancel_res_emp:
  "emp |-- Q \<Longrightarrow> P |-- P \<star>\<^sub>p Q"
  using derivable1_sepcon_emp_r derivable1_sepcon_mono derivable1_refl derivable1_trans by blast

lemma sepcon_cancel_end:
  "P |-- R \<Longrightarrow> emp |-- Q \<Longrightarrow> P |-- R \<star>\<^sub>p Q"
  using derivable1_sepcon_emp_r derivable1_sepcon_mono derivable1_trans by blast

lemma sepcon_prop_equiv:
  "P \<star>\<^sub>p \<lceil>Q\<rceil>\<^sub>p --||-- \<lceil>Q\<rceil>\<^sub>p && (P \<star>\<^sub>p TT)"
  unfolding logic_equiv_def derivable1_def sepcon_def coq_prop_def andp_def truep_def by blast

lemma exp_exp_right:
  "(\<exists>x. P |-- Q x) \<Longrightarrow> P |-- exp Q"
  by (rule exp_right_exists)

lemma exp_allp_left:
  "(\<exists>x. P x |-- Q) \<Longrightarrow> allp P |-- Q"
  unfolding derivable1_def allp_def by blast

lemma exp_allp_swap:
  "exp (\<lambda>x. allp (P x)) |-- allp (\<lambda>y. exp (\<lambda>x. P x y))"
  unfolding derivable1_def exp_def allp_def by blast

lemma allp_allp_swap:
  "allp (\<lambda>x. allp (P x)) |-- allp (\<lambda>y. allp (\<lambda>x. P x y))"
  unfolding derivable1_def allp_def by blast

lemma derivable1_wand_sepcon_adjoint:
  "x \<star>\<^sub>p y |-- z \<longleftrightarrow> x |-- y -\<star>\<^sub>p z"
  by (rule derivable1s_wand_sepcon_adjoint)

lemma sepcon_emp_logic_equiv':
  "emp \<star>\<^sub>p P --||-- P"
proof -
  have commute: "emp \<star>\<^sub>p P --||-- P \<star>\<^sub>p emp"
    by (rule logic_equiv_sepcon_comm)
  show ?thesis
    by (rule logic_equiv_trans[OF commute logic_equiv_sepcon_emp])
qed

lemma elim_wand_emp_emp:
  "emp --||-- emp -\<star>\<^sub>p emp"
proof (unfold logic_equiv_def, intro conjI)
  show "emp |-- emp -\<star>\<^sub>p emp"
    using derivable1s_wand_sepcon_adjoint derivable1_sepcon_emp_l by blast
  show "emp -\<star>\<^sub>p emp |-- emp"
  proof -
    have add_emp: "emp -\<star>\<^sub>p emp |--
        (emp -\<star>\<^sub>p emp) \<star>\<^sub>p emp"
      by (rule derivable1_sepcon_emp_r)
    show ?thesis
      by (rule derivable1_trans[OF add_emp derivable1_wand_elim1])
  qed
qed

lemma dump_spatial_left:
  assumes "Q"
  shows "P |-- \<lceil>Q\<rceil>\<^sub>p"
  using assms unfolding derivable1_def coq_prop_def by blast

lemma split_pure_and_spatial_goals:
  assumes "P |-- spatial" "P |-- pure"
  shows "P |-- pure && spatial"
  using assms unfolding derivable1_def andp_def by blast

lemma "_derivable1_andp_intros":
  assumes "P |-- A" "P |-- B"
  shows "P |-- A && B"
  using assms unfolding derivable1_def andp_def by blast

lemma add_pure_split:
  assumes "C |-- \<lceil>P\<rceil>\<^sub>p" "\<lceil>P\<rceil>\<^sub>p && C |-- F"
  shows "C |-- F"
  using assms unfolding derivable1_def andp_def coq_prop_def by blast

lemma sepcon_cancel_lhs_emp:
  assumes "Q |-- emp"
  shows "P \<star>\<^sub>p Q |-- P"
proof -
  have mono: "P \<star>\<^sub>p Q |-- P \<star>\<^sub>p emp"
    by (rule derivable1_sepcon_mono[OF derivable1_refl assms])
  show ?thesis
    by (rule derivable1_trans[OF mono derivable1_sepcon_emp_l])
qed

end

fun qcp_front_end_value_wf :: "front_end_type \<Rightarrow> front_end_type_value \<Rightarrow> bool" where
  "qcp_front_end_value_wf ty (FETV_Z z) =
    (ty \<noteq> FET_float \<and> ty \<noteq> FET_double \<and> ty \<noteq> FET_long_double)"
| "qcp_front_end_value_wf ty (FETV_float v) = (ty = FET_float)"
| "qcp_front_end_value_wf ty (FETV_double v) = (ty = FET_double)"
| "qcp_front_end_value_wf ty (FETV_long_double v) = (ty = FET_long_double)"

context simple_c_separation_logic
begin

lemma store_byte_weaken:
  "store_byte p v |-- store_byte_noninit p"
  using mstore_mstore_noninit
  unfolding store_byte_def store_byte_noninit_def derivable1_def by blast

lemma store_byte_eqm:
  "Byte.eqm v v' \<Longrightarrow> store_byte p v |-- store_byte p v'"
  using mstore_eqm unfolding store_byte_def derivable1_def by blast

lemma dup_store_byte_noninit:
  "store_byte_noninit p \<star>\<^sub>p store_byte_noninit p |-- \<lceil>False\<rceil>\<^sub>p"
  using dup_mstore_noninit
  unfolding store_byte_noninit_def derivable1_def sepcon_def coq_prop_def by blast

end

context SimpleC_Arch_Operations
begin

lemma arch_undef_store_ptr_eq:
  "undef_store_ptr x = \<lceil>isvalidptr x\<rceil>\<^sub>p && store_bytes_noninit x ptr_size"
  by (rule undef_store_ptr_def)

end

context DerivedPred_Operations_Internal
begin

lemmas forwarding_defs = addr_max_unsigned_def ptr_size_def ptr_align_def
  ptr_size_Z_def ptr_width_Z_def aligned_def bytes_eqm_def n_bytes_to_Z_def
  Z_to_n_bytes_def merge_n_bytes_def merge_short_def merge_int_def merge_int64_def

lemma arch_store_ptr_eq:
  "store_ptr x v = \<lceil>isvalidptr x \<and> valid_ptr_value v\<rceil>\<^sub>p && store_bytes_Z x ptr_size v"
  by (rule store_ptr_def)

end

context simple_c_separation_logic
begin

lemma automation_orp_left:
  assumes "P |-- A"
  shows "P |-- A || B"
  by (rule derivable1_trans[OF assms derivable1_orp_intros1])

lemma automation_orp_right:
  assumes "P |-- B"
  shows "P |-- A || B"
  by (rule derivable1_trans[OF assms derivable1_orp_intros2])

lemma automation_orp_split:
  assumes "A |-- C" "B |-- C"
  shows "A || B |-- C"
  by (rule derivable1_orp_elim[OF assms])

end

lemma qcp_automation_orp_left:
  assumes "DerivedNamesSig.derivable1 P A"
  shows "DerivedNamesSig.derivable1 P (DerivedNamesSig.orp A B)"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def by blast

lemma qcp_automation_orp_right:
  assumes "DerivedNamesSig.derivable1 P B"
  shows "DerivedNamesSig.derivable1 P (DerivedNamesSig.orp A B)"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def by blast

lemma qcp_automation_orp_split:
  assumes "DerivedNamesSig.derivable1 A C"
    and "DerivedNamesSig.derivable1 B C"
  shows "DerivedNamesSig.derivable1 (DerivedNamesSig.orp A B) C"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.orp_def by blast

lemma qcp_automation_derivable1_refl:
  "DerivedNamesSig.derivable1 P P"
  unfolding DerivedNamesSig.derivable1_def by blast

lemma qcp_automation_derivable1_trans:
  assumes "DerivedNamesSig.derivable1 P Q"
    and "DerivedNamesSig.derivable1 Q R"
  shows "DerivedNamesSig.derivable1 P R"
  using assms unfolding DerivedNamesSig.derivable1_def by blast

lemma qcp_automation_sepcon_mono:
  assumes "DerivedNamesSig.derivable1 P Q"
    and "DerivedNamesSig.derivable1 R S"
  shows "DerivedNamesSig.derivable1
    (DerivedNamesSig.sepcon join P R) (DerivedNamesSig.sepcon join Q S)"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def by blast

lemma qcp_automation_wand_sepcon_adjoint:
  "DerivedNamesSig.derivable1 P (DerivedNamesSig.wand join Q R) \<longleftrightarrow>
   DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon join P Q) R"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.wand_def
    DerivedNamesSig.sepcon_def by blast

lemma qcp_automation_dump_spatial_left:
  assumes P
  shows "DerivedNamesSig.derivable1 X (DerivedNamesSig.coq_prop P)"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def by blast

lemma qcp_automation_split_pure_spatial:
  assumes "DerivedNamesSig.derivable1 X spatial"
    and "DerivedNamesSig.derivable1 X pure"
  shows "DerivedNamesSig.derivable1 X (DerivedNamesSig.andp pure spatial)"
  using assms
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast

text \<open>Rocq mirror: SeparationLogic/CommonAssertion.v.\<close>

text \<open>
  These three support rules mention only the derived entailment and disjunction
  operations.  Keeping them outside @{locale simple_c_separation_logic}
  prevents unrelated store parameters from becoming unification variables
  when the public methods are used through a concrete interpretation.
\<close>

text \<open>The source all_list and its two constructors remain explicit logical
representation gaps. The rejected function-range datatype has been removed.
Rename uses typed ML terms; those are not an implementation of a public HOL
datatype. pure_Rename is also not yet implemented.\<close>

method_setup qcp_term_present = \<open>
  Args.term >> (fn needle => fn _ =>
    SIMPLE_METHOD' (fn index =>
      SUBGOAL (fn (goal, _) =>
        if Term.exists_subterm (fn term => term aconv needle) goal
        then all_tac
        else no_tac) index))
\<close>

method_setup qcp_nonempty_list_term = \<open>
  Args.term >> (fn value => fn _ =>
    SIMPLE_METHOD
      (case try HOLogic.dest_list value of
        SOME (_ :: _) => all_tac
      | _ => no_tac))
\<close>

ML \<open>
structure QCP_CommonAssertion_Automation =
struct
  fun get_head (term $ _) = get_head term
    | get_head term = term
end
\<close>

context CArchSig
begin

method unfold_arch =
  (simp add: ptr_width_Z_def ptr_size_Z_def aligned_def)
method fold_arch =
  (simp only: ptr_width_Z_def[symmetric]
    ptr_size_Z_def[symmetric] aligned_def[symmetric])
method solve_arch =
  (unfold ptr_width_Z_def ptr_size_Z_def aligned_def;
   (rule ptr_size_pos | presburger | auto))

end

ML_file "Support/CommonAssertion_Rename.ML"
ML_file "Support/CommonAssertion_Rewrite.ML"

ML \<open>
structure CommonAssertion_Strings =
struct
  fun select proposition =
    let
      val heads = [@{const_name FET_alias}, @{const_name FET_struct},
        @{const_name FET_union}, @{const_name FET_enum}, @{const_name LE_var},
        @{const_name LE_arrow_field}, @{const_name LE_dot_field}];
      val terms = CommonAssertion_Rewrite.nodes (Logic.strip_assums_concl proposition);
      fun strings head = map_filter (fn t => case strip_comb t of
        (Const(n,_),args) => if n=head andalso not(null args) then
          (case List.last args of s as Const(c,_) $ _ $ _ =>
            if c = @{const_name Cons} andalso fastype_of s = @{typ string} then SOME s else NONE
          | _=>NONE) else NONE
      | _=>NONE) terms;
    in SOME(map CommonAssertion_Rename.Ordinary
      (distinct Term.aconv (maps strings heads))) end;
end
\<close>
method_setup qcp_string_scope = \<open>Method.text_closure >> (fn callback => fn method_ctxt =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn (runtime_ctxt,st) =>
    CommonAssertion_Rename.rename_with CommonAssertion_Strings.select callback facts (method_ctxt,st)
    |> Seq.map_result (fn (_,result) => (runtime_ctxt,result)))))\<close>

ML \<open>
structure CommonAssertion_Witness =
struct
  val simplify = Method.Basic (fn ctxt => Method.METHOD (fn _ =>
    CommonAssertion_Rewrite.pure_simpl ctxt));
  fun normal (ctxt,st) =
    TACTIC_CONTEXT ctxt (CommonAssertion_Rewrite.poly ctxt st)
    |> Seq.maps_results (CommonAssertion_Rename.invoke simplify []);
  fun step left source_ctxt witness (ctxt,st) =
    TACTIC_CONTEXT ctxt (Subgoal.FOCUS (fn {context=inner,params,...} =>
      let
        fun actual n = if Variable.is_fixed source_ctxt n then NONE
          else (case AList.lookup (op =) params n of SOME ct => SOME(Thm.term_of ct)
            | NONE => (case Variable.lookup_fixed inner n of NONE=>NONE | SOME n' =>
                Option.map (fn T=>Free(n',T)) (Variable.default_type inner n')));
        val [poly] = Variable.polymorphic source_ctxt [witness];
        val replacements = map_filter (fn (n,T) => Option.map (fn t=>((n,T),t)) (actual n))
          (Term.add_frees poly []);
        val (types,_) = fold (fn ((_,T),t) => Sign.typ_unify (Proof_Context.theory_of inner)
            (T,fastype_of t)) replacements (Vartab.empty,Term.maxidx_of_term poly);
        val value = Term.map_types (Envir.norm_type types) poly
          |> Term.map_aterms (fn t as Free(n,_) => the_default t (actual n) | t=>t);
        val defs = map #3 (CommonAssertion_Rename.Data.get inner);
        val folded = Thm.term_of (Thm.lhs_of
          (CommonAssertion_Rename.fold_thm inner defs (Thm.reflexive (Thm.cterm_of inner value))));
        val increment = Term.maxidx_of_term folded + 1;
        val rule = Drule.infer_instantiate inner
          [(("witness",increment),Thm.cterm_of inner folded)]
          (Thm.incr_indexes increment
            (if left then @{thm qcp_forall_left} else @{thm qcp_exists_right}));
        val ordinary = Drule.infer_instantiate' inner
          [NONE,SOME(Thm.cterm_of inner folded)] (Thm.incr_indexes increment @{thm exI});
      in if left then resolve_tac inner [ordinary] 1 ORELSE resolve_tac inner [rule] 1
         else resolve_tac inner [rule] 1 end) ctxt 1 st);
  fun sequence left source_ctxt [] state = normal state
    | sequence left source_ctxt (w::ws) state =
        normal state |> Seq.maps_results (step left source_ctxt w)
        |> Seq.maps_results (fn next => if null ws then Seq.single(Seq.Result next)
          else sequence left source_ctxt ws next);
  fun invoke left args facts method_ctxt (runtime_ctxt,st) =
    if length args>20 then Seq.empty
    else let val callback = Method.Basic (fn _ => Method.CONTEXT_METHOD
          (fn _ => Method.RUNTIME (sequence left method_ctxt args)))
    in TACTIC_CONTEXT method_ctxt (Method.insert_tac method_ctxt facts 1 st)
      |> Seq.maps_results (CommonAssertion_Rename.rename_with CommonAssertion_Strings.select callback [])
      |> Seq.map_result (fn (_,result)=>(runtime_ctxt,result)) end;

  val pure_simplify = Method.Basic (fn ctxt => Method.METHOD (fn _ =>
    CommonAssertion_Rewrite.pure_intros ctxt));
  fun pure (ctxt,st) = TACTIC_CONTEXT ctxt (CommonAssertion_Rewrite.poly ctxt st)
    |> Seq.maps_results (CommonAssertion_Rename.invoke pure_simplify []);
  fun intro_step right name state = normal state |> Seq.maps_results (fn (ctxt,st) =>
    let
      val goal = Thm.term_of (Thm.cprem_of st 1);
      val old_names = map #1 (Logic.strip_params goal);
      val used = old_names @ map #1 (Term.add_frees goal []) @ map #1 (Variable.dest_fixes ctxt);
      fun finish result = (case name of NONE=>all_tac result
        | SOME n=>rename_tac [n] 1 result);
      val bad = (case name of NONE=>false | SOME "_"=>true
        | SOME n=>not(Symbol_Pos.is_identifier n) orelse member (op =) used n);
    in if bad then Seq.empty else TACTIC_CONTEXT ctxt
      ((resolve_tac ctxt [if right then @{thm qcp_forall_right} else @{thm qcp_exists_left}] 1
        THEN finish) st) end);
  fun intro_sequence right names state =
    let
      fun steps [] next = pure next
        | steps (name::rest) next = intro_step right name next |> Seq.maps_results (steps rest);
    in if null names then pure state
       else if right then steps names state
       else pure state |> Seq.maps_results (steps names) end;
  fun intro_invoke right names facts method_ctxt (runtime_ctxt,st) =
    if length names>20 then Seq.empty
    else let val callback = Method.Basic (fn _=>Method.CONTEXT_METHOD
          (fn _=>Method.RUNTIME (intro_sequence right names)))
    in TACTIC_CONTEXT method_ctxt (Method.insert_tac method_ctxt facts 1 st)
      |> Seq.maps_results (CommonAssertion_Rename.rename_with CommonAssertion_Strings.select callback [])
      |> Seq.map_result (fn (_,result)=>(runtime_ctxt,result)) end;
  fun explicit_allp ctxt term =
    (case strip_comb (CommonAssertion_Rename.head_view ctxt term) of
      (Const(n,_),args) => if n = @{const_name DerivedNamesSig.allp} andalso not(null args) then
        (case CommonAssertion_Rename.head_view ctxt (List.last args) of
          Abs(name,T,body)=>SOME(name,T,body) | _=>NONE) else NONE
    | _=>NONE);
  fun right_binder_step two (ctxt,st) =
    if Thm.nprems_of st=0 then Seq.empty else
    let val goal = HOLogic.dest_Trueprop (Logic.strip_assums_concl (Thm.term_of(Thm.cprem_of st 1)))
    in case CommonAssertion_Rewrite.binary @{const_name DerivedNamesSig.derivable1} goal of
      NONE=>Seq.empty
    | SOME(_,rhs)=>(case explicit_allp ctxt rhs of NONE=>Seq.empty | SOME(name,T,body)=>
        let val [dummy] = Name.variant_list (map #1(Variable.dest_fixes ctxt) @ Term.add_free_names body [])
              ["intros_probe"];
            val nested = explicit_allp ctxt (Term.subst_bound(Free(dummy,T),body));
            val chosen = if name="_" orelse name="" then NONE else SOME name;
        in if two andalso is_none nested then Seq.empty
           else intro_invoke true [chosen] [] ctxt (ctxt,st) end)
    end;
  fun intros_right state =
    let
      fun last next = (case Seq.pull(right_binder_step false next) of
        NONE=>Seq.single(Seq.Result next) | SOME(result,rest)=>Seq.cons result rest);
      fun loop next = (case Seq.pull(right_binder_step true next) of
        NONE=>last next | SOME(Seq.Error message,_)=>Seq.single(Seq.Error message)
      | SOME(Seq.Result result,_)=>if CommonAssertion_Rewrite.same_state(#2 next,#2 result)
          then last next else loop result);
    in loop state end;
end
\<close>

context DerivedPredSig_Internal
begin

method_setup poly_store_unfold = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.poly_unfold
    [(@{thm typed_poly_store_def},3),(@{thm poly_store_def},3),
     (@{thm poly_undef_store_def},2)] ctxt))\<close>

end

method_setup Intros = \<open>Scan.repeat (Scan.lift Parse.name) >> (fn names => fn ctxt =>
  Method.CONTEXT_METHOD(fn facts=>Method.RUNTIME
    (CommonAssertion_Witness.intro_invoke false (map SOME names) facts ctxt)))\<close>
method_setup Intros_r = \<open>Scan.repeat (Scan.lift Parse.name) >> (fn names => fn ctxt =>
  Method.CONTEXT_METHOD(fn facts=>Method.RUNTIME
    (CommonAssertion_Witness.intro_invoke true (map SOME names) facts ctxt)))\<close>
method_setup left_intro = \<open>Scan.lift Parse.name >> (fn name => fn _ =>
  Method.CONTEXT_METHOD(fn _=>Method.RUNTIME (CommonAssertion_Witness.intro_step false (SOME name))))\<close>
method_setup right_intro = \<open>Scan.lift Parse.name >> (fn name => fn _ =>
  Method.CONTEXT_METHOD(fn _=>Method.RUNTIME (CommonAssertion_Witness.intro_step true (SOME name))))\<close>
method_setup left_intro_any = \<open>Scan.succeed (fn _=>Method.CONTEXT_METHOD
  (fn _=>Method.RUNTIME (CommonAssertion_Witness.intro_step false NONE)))\<close>
method_setup right_intro_any = \<open>Scan.succeed (fn _=>Method.CONTEXT_METHOD
  (fn _=>Method.RUNTIME (CommonAssertion_Witness.intro_step true NONE)))\<close>
method_setup Rename = \<open>Method.text_closure >> (fn callback => fn method_ctxt =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn (runtime_ctxt,st) =>
    CommonAssertion_Rename.invoke callback facts (method_ctxt,st)
    |> Seq.map_result (fn (_,result) => (runtime_ctxt,result)))))\<close>
method get_head for t :: "'a" = (qcp_term_present t)
method sep_lift_L for assertions :: "'a set list" =
  (qcp_nonempty_list_term assertions;
   rule LogicTheoremSig.isabelle_sepcon_assoc_right_to_left;
   unfold_locales)
method_setup Unfold = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.unfold_goal ctxt))\<close>
method_setup Intros_R = \<open>Scan.succeed (fn _=>Method.CONTEXT_METHOD
  (fn _=>Method.RUNTIME CommonAssertion_Witness.intros_right))\<close>
method_setup apply_sepcon_adjoint = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (fn st => if Thm.nprems_of st=0 then no_tac st else
    case CommonAssertion_Rewrite.binary @{const_name DerivedNamesSig.derivable1}
       (CommonAssertion_Rewrite.conclusion st) of
    SOME(_,rhs) => if CommonAssertion_Rewrite.named @{const_name DerivedNamesSig.wand} rhs
      then resolve_tac ctxt [@{thm qcp_automation_wand_sepcon_adjoint[THEN iffD2]}] 1 st
      else no_tac st
  | NONE=>no_tac st))\<close>
method subst_eqs = (qcp_subst_eqs)
method_setup Exists = \<open>Scan.repeat Args.term >> (fn args => fn ctxt =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME
    (CommonAssertion_Witness.invoke false args facts ctxt)))\<close>
method_setup Exists_l = \<open>Scan.repeat Args.term >> (fn args => fn ctxt =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME
    (CommonAssertion_Witness.invoke true args facts ctxt)))\<close>
method Left = (rule qcp_automation_orp_left)
method Right = (rule qcp_automation_orp_right)
method_setup Split = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.split_prepare ctxt THEN resolve_tac ctxt [@{thm qcp_automation_orp_split}] 1))\<close>
method_setup Intro_any = \<open>Scan.succeed (fn ctxt => Method.CONTEXT_METHOD
  (fn facts=>Method.RUNTIME (CommonAssertion_Witness.intro_invoke false [NONE] facts ctxt)))\<close>

method_setup qcp_source_auto_core = \<open>Scan.succeed (fn ctxt =>
  SIMPLE_METHOD (CommonAssertion_Rewrite.core_auto ctxt))\<close>
method simpl_auto_with methods tac =
  (solves \<open>qcp_source_auto_core\<close> | solves \<open>tac\<close>)
method simpl_entail_with methods tac =
  (match conclusion in
    "P \<and> Q" (cut) for P Q \<Rightarrow> \<open>rule conjI; simpl_entail_with tac\<close>
  \<bar> _ \<Rightarrow> \<open>(simpl_auto_with tac)?\<close>)
method simpl_entail = (simpl_entail_with \<open>presburger | linarith | int_auto\<close>)

method_setup entailer_pure = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.pure_simpl ctxt THEN CommonAssertion_Rewrite.sep_assoc ctxt
    THEN CommonAssertion_Rewrite.and_cancel ctxt))\<close>
method_setup pureIntros_without_rename = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.pure_intros ctxt))\<close>
method_setup qcp_poly_store_step = \<open>Scan.succeed (fn ctxt =>
  SIMPLE_METHOD (CommonAssertion_Rewrite.poly ctxt))\<close>
method pureIntros = (qcp_poly_store_step; Rename \<open>pureIntros_without_rename\<close>)
method_setup asrt_easysimpl = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.easy ctxt))\<close>
method_setup asrt_complex_simpl = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.complex ctxt))\<close>
method_setup asrt_simpl_pure = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.pure_simpl ctxt))\<close>
method asrt_simpl = (qcp_poly_store_step; Rename \<open>asrt_simpl_pure\<close>)
method normalize = (qcp_string_scope \<open>asrt_simpl\<close>)
method eExists = (qcp_string_scope \<open>asrt_simpl; rule qcp_exists_right\<close>)
method simpl_auto = (simpl_auto_with \<open>presburger | linarith | int_auto\<close>)
method_setup solve_auto = \<open>Args.term >> (fn p => fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.solve_auto p ctxt))\<close>
method_setup sepcon_cancel = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.focus CommonAssertion_Rewrite.sep_cancel ctxt))\<close>
method_setup sepcon_lift = \<open>Args.term >> (fn p => fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.focus (CommonAssertion_Rewrite.sep_lift p) ctxt))\<close>
method derivable1_refl_tac = (rule qcp_automation_derivable1_refl)
method_setup elim_emp = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.repeat (Named_Theorems.get ctxt @{named_theorems common_sep_emp}) ctxt))\<close>
method_setup qcp_wand_emp_step = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.once (Named_Theorems.get ctxt @{named_theorems common_wand_emp}) ctxt))\<close>
method wand_elim = ((changed \<open>(qcp_wand_emp_step)?; elim_emp;
  (apply_sepcon_adjoint)?; (Intros_R)?\<close>)+)?
method pre_process_pure = (pureIntros_without_rename; wand_elim; asrt_simpl_pure)
method_setup TT_simpl = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.tt ctxt))\<close>
method_setup andp_assoc_change = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.assoc ctxt))\<close>
method_setup sepcon_assoc_change = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.sep_assoc ctxt))\<close>
method_setup coq_prop_lift = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (CommonAssertion_Rewrite.pure_lift ctxt))\<close>
method_setup andp_cancel = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.and_cancel ctxt))\<close>
method_setup andp_lift = \<open>Args.term >> (fn p => fn ctxt => SIMPLE_METHOD
  (CommonAssertion_Rewrite.focus (CommonAssertion_Rewrite.and_lift p) ctxt))\<close>
method_setup Intros_r_any = \<open>Scan.succeed (fn ctxt => Method.CONTEXT_METHOD
  (fn facts=>Method.RUNTIME (CommonAssertion_Witness.intro_invoke true [NONE] facts ctxt)))\<close>
method_setup qcp_left_associate = \<open>Scan.succeed(fn ctxt=>SIMPLE_METHOD
  (CommonAssertion_Rewrite.repeat [@{thm qcp_and_assoc[symmetric]}] ctxt))\<close>
method_setup qcp_split_mixed = \<open>Scan.succeed(fn ctxt=>SIMPLE_METHOD
  (CommonAssertion_Rewrite.split_mixed ctxt))\<close>
method_setup qcp_split_pures = \<open>Scan.succeed(fn ctxt=>SIMPLE_METHOD
  (CommonAssertion_Rewrite.split_pures ctxt))\<close>
method split_pure_spatial = (normalize; asrt_simpl_pure; qcp_left_associate; qcp_split_mixed)
method split_pures = (asrt_simpl_pure; qcp_left_associate; qcp_split_pures)
method dump_pre_spatial =
  (rule qcp_automation_dump_spatial_left)
method dump_pure_right =
  (rule qcp_automation_dump_spatial_left)
method split_pure_and_solve = (split_pures; (solves \<open>dump_pre_spatial; qcp_source_auto_core\<close>)?)
method set_String_name = (simp add: Let_def)
method subst_all_strings = (simp add: Let_def)
method entailer_with methods solver =
  (qcp_string_scope \<open>qcp_poly_store_step;
    Rename \<open>entailer_pure\<close>; simpl_entail_with solver\<close>)
method cancel = (qcp_string_scope \<open>Rename \<open>sepcon_cancel\<close>\<close>)
method entailer_bang = (entailer_with \<open>presburger | linarith | int_auto\<close>)
method LLM_pre_process_tac methods solver =
  ((Unfold)?; ((rule disjI1)?); (intro allI impI)?; qcp_poly_store_step;
   Rename \<open>pre_process_pure\<close>; (solves \<open>entailer_with solver\<close>)?)
method LLM_pre_process methods solver = (LLM_pre_process_tac solver)
method pre_process = (LLM_pre_process_tac \<open>presburger | linarith | int_auto\<close>)
method pre_process_default = (pre_process)
method qcp_finish_empty =
  (match conclusion in
    "DerivedNamesSig.derivable1 (DerivedNamesSig.emp U) (DerivedNamesSig.coq_prop P)" for U P
      \<Rightarrow> \<open>dump_pre_spatial\<close>
  \<bar> "DerivedNamesSig.derivable1 (DerivedNamesSig.emp U) (DerivedNamesSig.emp U)" for U
      \<Rightarrow> \<open>cancel\<close>)
method aggressive_pre_process =
  ((Unfold)?; ((rule disjI2)?); (intro allI impI)?; qcp_poly_store_step;
   Rename \<open>pre_process_pure\<close>;
   ((changed \<open>split_pure_spatial | split_pures\<close>)+)?;
   (solves \<open>cancel\<close>)?; (qcp_finish_empty)?)
text \<open>Authorized source-tactic repair: equivalence inputs use their forward
  proof. The derived fact is local to theorem composition, not inserted into
  the user's hypotheses; consequently no temporary fact survives any branch.
  This does not certify the still-incomplete general application search.\<close>
method sep_apply uses rule =
  (qcp_application_left rule: rule)
method sep_apply_left uses rule =
  (sep_apply rule: rule)
method sep_apply_right uses rule =
  (qcp_application_right rule: rule)
method sep_apply_l_atomic uses rule = (sep_apply_left rule: rule)
method sep_apply_r_atomic uses rule = (sep_apply_right rule: rule)
method prop_apply uses rule = (qcp_application_prop rule: rule)
method prop_apply_p uses rule = (qcp_application_prop_explicit rule: rule)
method Goal_apply uses rule =
  (solves \<open>(rule rule)
   | (sep_apply_left rule: rule; entailer_bang)
   | (sep_apply_right rule: rule; entailer_bang)
   | (sep_apply rule: rule; entailer_bang)
   | (prop_apply rule: rule; entailer_bang)\<close>)


text \<open>The public storage interfaces depend only on architecture, memory and
  the two source endian operations. Program layouts belong to a separate CEnv.\<close>

locale DerivedPred_Operations = DerivedPred_Operations_Internal
    arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
    byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
    "CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z"
    "CEndian_Operations.merge_short endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int64 endian_n_bytes_to_Z"
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"

locale DerivedPredSig = DerivedPred_Operations arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_n_bytes_to_Z endian_Z_to_n_bytes +
  laws?: simple_c_arch_separation_logic arch_ptr_size arch_ptr_align arch_addr_max_unsigned
    join is_unit mstore mstore_noninit +
  source_endian: CEndianSig endian_n_bytes_to_Z endian_Z_to_n_bytes
  for arch_ptr_size :: nat and arch_ptr_align :: int and arch_addr_max_unsigned :: int
    and join :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
    and is_unit :: "'m \<Rightarrow> bool"
    and mstore :: "addr \<Rightarrow> int \<Rightarrow> 'm Model_L"
    and mstore_noninit :: "addr \<Rightarrow> 'm Model_L"
    and endian_n_bytes_to_Z :: "nat \<Rightarrow> int list \<Rightarrow> int"
    and endian_Z_to_n_bytes :: "int \<Rightarrow> nat \<Rightarrow> int list"
begin

sublocale retained?: DerivedPredSig_Internal
    arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit
    byte_vector_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes
    "CEndian_Operations.merge_n_bytes endian_n_bytes_to_Z"
    "CEndian_Operations.merge_short endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int endian_n_bytes_to_Z"
    "CEndian_Operations.merge_int64 endian_n_bytes_to_Z"
  by unfold_locales

end


end

