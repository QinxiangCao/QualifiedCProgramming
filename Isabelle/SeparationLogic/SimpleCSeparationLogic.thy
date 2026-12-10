theory SimpleCSeparationLogic
  imports "./Array3Lib" "./PtrArray2Lib" "./MapLib" "./StringLib"
    "./Assertion" "./FunAssertion" "./CriticalSTS"
begin

text \<open>Rocq SeparationLogic/SeparationLogic.v. The source modules fix
their memory model, architecture and endian operations. CNotation operations are fixed source constants. The source modules own
fixed literal-pool constants with their five inherited source laws; generic
assemblies retain selectable operations. The assembly helper is structural support, not a source target.\<close>

locale SimpleC_Rules_Assembly =
  Array3LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  PtrArray2LibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  MapLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv +
  StringLibSig_Internal arch_ptr_size arch_ptr_align arch_addr_max_unsigned join is_unit mstore mstore_noninit endian_bytes_eqm endian_n_bytes_to_Z endian_Z_to_n_bytes endian_merge_n_bytes endian_merge_short endian_merge_int endian_merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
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
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> 'm Model_L"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> 'm Model_L"

interpretation source_memory: Assertion.SL by unfold_locales

locale CRules32_Internal = SimpleC_Rules_Assembly
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore Assertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (Mem.mem) set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (Mem.mem) set"
begin


lemma ptr_size_eq_4: "ptr_size = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch32.ptr_size_def)
lemma ptr_size_Z_eq_4: "ptr_size_Z = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch32.ptr_size_def)
lemma addr_max_unsigned_eq_int: "addr_max_unsigned = Int.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch32.addr_max_unsigned_def)

lemma undef_store_ptr_align4_32:
  "undef_store_ptr x |-- store_align4_n 1"
  by (rule undef_store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_align4_32:
  "store_ptr x v |-- store_align4_n 1"
  by (rule store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_store_uint_32:
  "store_ptr x v |-- store_uint x v"
  by (rule store_ptr_store_uint[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

setup \<open>Sign.mandatory_path "CRules32"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (Mem.mem) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (Mem.mem) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
    Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    CRules32.GlobalStrings CRules32.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale CRules32
begin

sublocale retained?: CRules32_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  CRules32.GlobalStrings CRules32.GlobalStrings_missing
  using CRules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale CRules = CRules32

locale CRules64_Internal = SimpleC_Rules_Assembly
  CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore Assertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (Mem.mem) set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (Mem.mem) set"
begin


lemma ptr_size_eq_8: "ptr_size = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch64.ptr_size_def)
lemma ptr_size_Z_eq_8: "ptr_size_Z = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch64.ptr_size_def)
lemma addr_max_unsigned_eq_int64: "addr_max_unsigned = Int64.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch64.addr_max_unsigned_def)

lemma undef_store_ptr_undef_store_uint64_64:
  "undef_store_ptr x |-- undef_store_uint64 x"
  by (rule undef_store_ptr_undef_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma undef_store_ptr_align4_64:
  "undef_store_ptr x |-- store_align4_n 2"
  by (rule derivable1_trans[OF undef_store_ptr_undef_store_uint64_64 undef_store_uint64_align4])
lemma store_ptr_align4_64:
  "store_ptr x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_ptr_undef_store_ptr undef_store_ptr_align4_64])
lemma store_ptr_store_uint64_64:
  "store_ptr x v |-- store_uint64 x v"
  by (rule store_ptr_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

setup \<open>Sign.mandatory_path "CRules64"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (Mem.mem) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (Mem.mem) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
    Assertion.SL.join Assertion.SL.is_unit Assertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    CRules64.GlobalStrings CRules64.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale CRules64
begin

sublocale retained?: CRules64_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  CRules64.GlobalStrings CRules64.GlobalStrings_missing
  using CRules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale naiver_C_Rules32_Internal = SimpleC_Rules_Assembly
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore ConAssertion.naive_CSL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
begin
sublocale sts?: ConAssertion.STS_naive by unfold_locales
sublocale csl?: ConAssertion.CSL ConAssertion.naive_S "\<lambda>_. {}" "\<lambda>_. ()" "\<lambda>_. {}" "\<lambda>_. ()"
  by (rule ConAssertion.naive_CSL.CSL_axioms)
end

setup \<open>Sign.mandatory_path "naiver_C_Rules32"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
    ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    naiver_C_Rules32.GlobalStrings naiver_C_Rules32.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale naiver_C_Rules32
begin

sublocale retained?: naiver_C_Rules32_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  naiver_C_Rules32.GlobalStrings naiver_C_Rules32.GlobalStrings_missing
  using naiver_C_Rules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale naiver_C_Rules64_Internal = SimpleC_Rules_Assembly
  CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore ConAssertion.naive_CSL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
begin
sublocale sts?: ConAssertion.STS_naive by unfold_locales
sublocale csl?: ConAssertion.CSL ConAssertion.naive_S "\<lambda>_. {}" "\<lambda>_. ()" "\<lambda>_. {}" "\<lambda>_. ()"
  by (rule ConAssertion.naive_CSL.CSL_axioms)
end

setup \<open>Sign.mandatory_path "naiver_C_Rules64"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> ((unit,unit) ConAssertion.Lstate) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
    ConAssertion.naive_CSL.join ConAssertion.naive_CSL.is_unit ConAssertion.naive_CSL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    naiver_C_Rules64.GlobalStrings naiver_C_Rules64.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale naiver_C_Rules64
begin

sublocale retained?: naiver_C_Rules64_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  naiver_C_Rules64.GlobalStrings naiver_C_Rules64.GlobalStrings_missing
  using naiver_C_Rules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale naive_C_Rules32_Internal = SimpleC_Rules_Assembly
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> FunAssertion.SL.model set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> FunAssertion.SL.model set"
begin


lemma ptr_size_eq_4: "ptr_size = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch32.ptr_size_def)
lemma ptr_size_Z_eq_4: "ptr_size_Z = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch32.ptr_size_def)
lemma addr_max_unsigned_eq_int: "addr_max_unsigned = Int.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch32.addr_max_unsigned_def)

lemma undef_store_ptr_align4_32:
  "undef_store_ptr x |-- store_align4_n 1"
  by (rule undef_store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_align4_32:
  "store_ptr x v |-- store_align4_n 1"
  by (rule store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_store_uint_32:
  "store_ptr x v |-- store_uint x v"
  by (rule store_ptr_store_uint[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

interpretation source_function_memory: FunAssertion.SL by unfold_locales

text \<open>Each parameter-free source module owns its literal-pool constants.
  Only the existing five StringLibSig_Internal laws are assumed here; architecture,
  memory, endian and storage properties are proved by their implementations.
  The generic StringLibSig_Internal still permits independent literal-pool instances.\<close>

setup \<open>Sign.mandatory_path "naive_C_Rules32"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (FunAssertion.SL.model) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (FunAssertion.SL.model) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    naive_C_Rules32.GlobalStrings naive_C_Rules32.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale naive_C_Rules32
begin

sublocale retained?: naive_C_Rules32_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  naive_C_Rules32.GlobalStrings naive_C_Rules32.GlobalStrings_missing
  using naive_C_Rules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale naive_C_Rules_Internal = naive_C_Rules32_Internal

locale naive_C_Rules = naive_C_Rules32

locale naive_C_Rules64_Internal = SimpleC_Rules_Assembly
  CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.BigEndian.bytes_eqm CArch.BigEndian.n_bytes_to_Z CArch.BigEndian.Z_to_n_bytes CArch.BigEndian.merge_n_bytes CArch.BigEndian.merge_short CArch.BigEndian.merge_int CArch.BigEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> FunAssertion.SL.model set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> FunAssertion.SL.model set"
begin


lemma ptr_size_eq_8: "ptr_size = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch64.ptr_size_def)
lemma ptr_size_Z_eq_8: "ptr_size_Z = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch64.ptr_size_def)
lemma addr_max_unsigned_eq_int64: "addr_max_unsigned = Int64.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch64.addr_max_unsigned_def)

lemma undef_store_ptr_undef_store_uint64_64:
  "undef_store_ptr x |-- undef_store_uint64 x"
  by (rule undef_store_ptr_undef_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma undef_store_ptr_align4_64:
  "undef_store_ptr x |-- store_align4_n 2"
  by (rule derivable1_trans[OF undef_store_ptr_undef_store_uint64_64 undef_store_uint64_align4])
lemma store_ptr_align4_64:
  "store_ptr x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_ptr_undef_store_ptr undef_store_ptr_align4_64])
lemma store_ptr_store_uint64_64:
  "store_ptr x v |-- store_uint64 x v"
  by (rule store_ptr_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

setup \<open>Sign.mandatory_path "naive_C_Rules64"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (FunAssertion.SL.model) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (FunAssertion.SL.model) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    naive_C_Rules64.GlobalStrings naive_C_Rules64.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale naive_C_Rules64
begin

sublocale retained?: naive_C_Rules64_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  naive_C_Rules64.GlobalStrings naive_C_Rules64.GlobalStrings_missing
  using naive_C_Rules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale Snaive_C_Rules32_Internal = SimpleC_Rules_Assembly
  CArch.Arch32.ptr_size CArch.Arch32.ptr_align CArch.Arch32.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> FunAssertion.SL.model set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> FunAssertion.SL.model set"
begin


lemma ptr_size_eq_4: "ptr_size = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch32.ptr_size_def)
lemma ptr_size_Z_eq_4: "ptr_size_Z = 4"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch32.ptr_size_def)
lemma addr_max_unsigned_eq_int: "addr_max_unsigned = Int.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch32.addr_max_unsigned_def)

lemma undef_store_ptr_align4_32:
  "undef_store_ptr x |-- store_align4_n 1"
  by (rule undef_store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_align4_32:
  "store_ptr x v |-- store_align4_n 1"
  by (rule store_ptr_align4[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma store_ptr_store_uint_32:
  "store_ptr x v |-- store_uint x v"
  by (rule store_ptr_store_uint[OF ptr_size_eq_4])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

setup \<open>Sign.mandatory_path "Snaive_C_Rules32"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (FunAssertion.SL.model) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (FunAssertion.SL.model) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch32.ptr_size CArch.Arch32.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    Snaive_C_Rules32.GlobalStrings Snaive_C_Rules32.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale Snaive_C_Rules32
begin

sublocale retained?: Snaive_C_Rules32_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  Snaive_C_Rules32.GlobalStrings Snaive_C_Rules32.GlobalStrings_missing
  using Snaive_C_Rules32.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

locale Snaive_C_Rules = Snaive_C_Rules32

locale Snaive_C_Rules64_Internal = SimpleC_Rules_Assembly
  CArch.Arch64.ptr_size CArch.Arch64.ptr_align CArch.Arch64.addr_max_unsigned FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore FunAssertion.SL.mstore_noninit CArch.LittleEndian.bytes_eqm CArch.LittleEndian.n_bytes_to_Z CArch.LittleEndian.Z_to_n_bytes CArch.LittleEndian.merge_n_bytes CArch.LittleEndian.merge_short CArch.LittleEndian.merge_int CArch.LittleEndian.merge_int64 sizeof_struct_type sizeof_union_type sizeof_enum_type sizeof_alias_type eval_addr_expr rvalue_expr_equiv lvalue_expr_equiv GlobalStrings GlobalStrings_missing
  for sizeof_struct_type :: "string \<Rightarrow> int"
    and sizeof_union_type :: "string \<Rightarrow> int"
    and sizeof_enum_type :: "string \<Rightarrow> int"
    and sizeof_alias_type :: "string \<Rightarrow> int"
    and eval_addr_expr :: "rvalue_expr \<Rightarrow> addr"
    and rvalue_expr_equiv :: "rvalue_expr \<Rightarrow> rvalue_expr \<Rightarrow> bool"
    and lvalue_expr_equiv :: "lvalue_expr \<Rightarrow> lvalue_expr \<Rightarrow> bool"
    and GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> FunAssertion.SL.model set"
    and GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> FunAssertion.SL.model set"
begin


lemma ptr_size_eq_8: "ptr_size = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_def CArch.Arch64.ptr_size_def)
lemma ptr_size_Z_eq_8: "ptr_size_Z = 8"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.ptr_size_Z_def CArch_Operations.ptr_size_Z_def CArch.Arch64.ptr_size_def)
lemma addr_max_unsigned_eq_int64: "addr_max_unsigned = Int64.max_unsigned"
  by (simp add: CommonAssertion.DerivedPred_Operations_Internal.addr_max_unsigned_def CArch.Arch64.addr_max_unsigned_def)

lemma undef_store_ptr_undef_store_uint64_64:
  "undef_store_ptr x |-- undef_store_uint64 x"
  by (rule undef_store_ptr_undef_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)
lemma undef_store_ptr_align4_64:
  "undef_store_ptr x |-- store_align4_n 2"
  by (rule derivable1_trans[OF undef_store_ptr_undef_store_uint64_64 undef_store_uint64_align4])
lemma store_ptr_align4_64:
  "store_ptr x v |-- store_align4_n 2"
  by (rule derivable1_trans[OF store_ptr_undef_store_ptr undef_store_ptr_align4_64])
lemma store_ptr_store_uint64_64:
  "store_ptr x v |-- store_uint64 x v"
  by (rule store_ptr_store_uint64[OF ptr_size_eq_8])
    (simp add: DerivedPred_Operations_Internal.ptr_align_def Arch32.ptr_align_def Arch64.ptr_align_def)

end

setup \<open>Sign.mandatory_path "Snaive_C_Rules64"\<close>

consts GlobalStrings :: "(string \<Rightarrow> addr) \<Rightarrow> (FunAssertion.SL.model) set"
consts GlobalStrings_missing :: "(string \<Rightarrow> addr) \<Rightarrow> string list \<Rightarrow> (FunAssertion.SL.model) set"

axiomatization where literal_pool_contract:
  "StringLibSig_Internal_axioms CArch.Arch64.ptr_size CArch.Arch64.addr_max_unsigned
    FunAssertion.SL.join FunAssertion.SL.is_unit FunAssertion.SL.mstore
    CNotation.sizeof_struct_type CNotation.sizeof_union_type
    CNotation.sizeof_enum_type CNotation.sizeof_alias_type
    Snaive_C_Rules64.GlobalStrings Snaive_C_Rules64.GlobalStrings_missing"

setup \<open>Sign.parent_path\<close>

locale Snaive_C_Rules64
begin

sublocale retained?: Snaive_C_Rules64_Internal
  CNotation.sizeof_struct_type CNotation.sizeof_union_type CNotation.sizeof_enum_type CNotation.sizeof_alias_type CNotation.eval_addr_expr CNotation.rvalue_expr_equiv CNotation.lvalue_expr_equiv
  Snaive_C_Rules64.GlobalStrings Snaive_C_Rules64.GlobalStrings_missing
  using Snaive_C_Rules64.literal_pool_contract
  by unfold_locales (auto simp: StringLibSig_Internal_axioms_def)

end

consts field_address :: "int \<Rightarrow> string \<Rightarrow> string \<Rightarrow> int"

locale Field_Address_Operations

definition should_be_equal :: "'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "should_be_equal x y \<longleftrightarrow> True"

end
