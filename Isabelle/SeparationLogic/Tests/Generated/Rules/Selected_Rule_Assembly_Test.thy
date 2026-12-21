theory Selected_Rule_Assembly_Test
  imports "SimpleC_SL.SimpleCSeparationLogic" "SimpleC_SL.NestedCriticalSTS"
begin
ML \<open>
  val _ = if Sign.declared_const @{theory} "SimpleCSeparationLogic.field_address"
    then error "Legacy global field address bypasses CEnv" else ();
  val assembly_parameters = ["arch_ptr_size", "arch_ptr_align", "arch_addr_max_unsigned",
    "join", "is_unit", "mstore", "mstore_noninit", "endian_bytes_eqm",
    "endian_n_bytes_to_Z", "endian_Z_to_n_bytes", "endian_merge_n_bytes",
    "endian_merge_short", "endian_merge_int", "endian_merge_int64",
    "GlobalStrings", "GlobalStrings_missing"];
  fun check_parameters name expected =
    if map (fn ((n, _), _) => n) (Locale.params_of @{theory} name) = expected
    then () else error ("Rules assembly acquired a program/layout dependency: " ^ name);
  val _ = check_parameters @{locale SimpleC_Rules_Assembly} assembly_parameters;
  val _ = List.app (fn name => check_parameters name ["GlobalStrings", "GlobalStrings_missing"])
    [@{locale CRules32_Internal}, @{locale CRules64_Internal},
     @{locale naiver_C_Rules32_Internal}, @{locale naiver_C_Rules64_Internal},
     @{locale Snaive_C_Rules32_Internal}, @{locale Snaive_C_Rules64_Internal}];
  val _ = List.app (fn name => check_parameters name [])
    [@{locale CRules32}, @{locale CRules64},
     @{locale naiver_C_Rules32}, @{locale naiver_C_Rules64},
     @{locale Snaive_C_Rules32}, @{locale Snaive_C_Rules64}];
\<close>


text \<open>The fallback is a per-module sidecar, not an extra Rules parameter.
Distinct constant identities do not assert that their arbitrary values differ.\<close>

ML \<open>
  val profile_defaults = [
    (@{const_name CRules32.CEnvInstance},
      [@{const_name CRules32.default_variable_address},
       @{const_name CRules32.default_variable_type},
       @{const_name CRules32.default_field_type},
       @{const_name CRules32.default_field_address}]),
    (@{const_name CRules64.CEnvInstance},
      [@{const_name CRules64.default_variable_address},
       @{const_name CRules64.default_variable_type},
       @{const_name CRules64.default_field_type},
       @{const_name CRules64.default_field_address}]),
    (@{const_name naiver_C_Rules32.CEnvInstance},
      [@{const_name naiver_C_Rules32.default_variable_address},
       @{const_name naiver_C_Rules32.default_variable_type},
       @{const_name naiver_C_Rules32.default_field_type},
       @{const_name naiver_C_Rules32.default_field_address}]),
    (@{const_name naiver_C_Rules64.CEnvInstance},
      [@{const_name naiver_C_Rules64.default_variable_address},
       @{const_name naiver_C_Rules64.default_variable_type},
       @{const_name naiver_C_Rules64.default_field_type},
       @{const_name naiver_C_Rules64.default_field_address}]),
    (@{const_name naive_C_Rules32.CEnvInstance},
      [@{const_name naive_C_Rules32.default_variable_address},
       @{const_name naive_C_Rules32.default_variable_type},
       @{const_name naive_C_Rules32.default_field_type},
       @{const_name naive_C_Rules32.default_field_address}]),
    (@{const_name naive_C_Rules64.CEnvInstance},
      [@{const_name naive_C_Rules64.default_variable_address},
       @{const_name naive_C_Rules64.default_variable_type},
       @{const_name naive_C_Rules64.default_field_type},
       @{const_name naive_C_Rules64.default_field_address}]),
    (@{const_name Snaive_C_Rules32.CEnvInstance},
      [@{const_name Snaive_C_Rules32.default_variable_address},
       @{const_name Snaive_C_Rules32.default_variable_type},
       @{const_name Snaive_C_Rules32.default_field_type},
       @{const_name Snaive_C_Rules32.default_field_address}]),
    (@{const_name Snaive_C_Rules64.CEnvInstance},
      [@{const_name Snaive_C_Rules64.default_variable_address},
       @{const_name Snaive_C_Rules64.default_variable_type},
       @{const_name Snaive_C_Rules64.default_field_type},
       @{const_name Snaive_C_Rules64.default_field_address}])
    ];
  val operation_types = [@{typ "string \<Rightarrow> addr"},
    @{typ "string \<Rightarrow> c_object_type"},
    @{typ "c_object_type \<Rightarrow> string \<Rightarrow> c_object_type option"},
    @{typ "addr \<Rightarrow> c_object_type \<Rightarrow> string \<Rightarrow> addr option"}];
  val _ = List.app (fn (env, operations) =>
    if Sign.the_const_type @{theory} env = @{typ c_env}
       andalso map (Sign.the_const_type @{theory}) operations = operation_types
    then () else error ("Default CEnv signature changed: " ^ env)) profile_defaults;
  val names = maps (fn (env, operations) => env :: operations) profile_defaults;
  val _ = if length (distinct (op =) names) = length names then ()
    else error "Different Rules modules share a default operation constant";
  val _ = if null (Thm_Deps.all_oracles
    @{thms CRules32.CEnvInstance_def CRules64.CEnvInstance_def naiver_C_Rules32.CEnvInstance_def naiver_C_Rules64.CEnvInstance_def naive_C_Rules32.CEnvInstance_def naive_C_Rules64.CEnvInstance_def Snaive_C_Rules32.CEnvInstance_def Snaive_C_Rules64.CEnvInstance_def})
    then () else error "Default environment construction uses an oracle";
\<close>

lemma CRules32_default_env_fields:
  "cenv_ptr_size CRules32.CEnvInstance = 4 \<and>
   cenv_sizeof_struct_type CRules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type CRules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type CRules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type CRules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address CRules32.CEnvInstance = CRules32.default_variable_address \<and>
   cenv_variable_type CRules32.CEnvInstance = CRules32.default_variable_type \<and>
   cenv_field_type CRules32.CEnvInstance = CRules32.default_field_type \<and>
   cenv_field_address CRules32.CEnvInstance = CRules32.default_field_address"
  by (simp add: CRules32.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch32.ptr_size_def)

lemma CRules64_default_env_fields:
  "cenv_ptr_size CRules64.CEnvInstance = 8 \<and>
   cenv_sizeof_struct_type CRules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type CRules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type CRules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type CRules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address CRules64.CEnvInstance = CRules64.default_variable_address \<and>
   cenv_variable_type CRules64.CEnvInstance = CRules64.default_variable_type \<and>
   cenv_field_type CRules64.CEnvInstance = CRules64.default_field_type \<and>
   cenv_field_address CRules64.CEnvInstance = CRules64.default_field_address"
  by (simp add: CRules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch64.ptr_size_def)

lemma naiver_C_Rules32_default_env_fields:
  "cenv_ptr_size naiver_C_Rules32.CEnvInstance = 4 \<and>
   cenv_sizeof_struct_type naiver_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type naiver_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type naiver_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type naiver_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address naiver_C_Rules32.CEnvInstance = naiver_C_Rules32.default_variable_address \<and>
   cenv_variable_type naiver_C_Rules32.CEnvInstance = naiver_C_Rules32.default_variable_type \<and>
   cenv_field_type naiver_C_Rules32.CEnvInstance = naiver_C_Rules32.default_field_type \<and>
   cenv_field_address naiver_C_Rules32.CEnvInstance = naiver_C_Rules32.default_field_address"
  by (simp add: naiver_C_Rules32.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch32.ptr_size_def)

lemma naiver_C_Rules64_default_env_fields:
  "cenv_ptr_size naiver_C_Rules64.CEnvInstance = 8 \<and>
   cenv_sizeof_struct_type naiver_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type naiver_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type naiver_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type naiver_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address naiver_C_Rules64.CEnvInstance = naiver_C_Rules64.default_variable_address \<and>
   cenv_variable_type naiver_C_Rules64.CEnvInstance = naiver_C_Rules64.default_variable_type \<and>
   cenv_field_type naiver_C_Rules64.CEnvInstance = naiver_C_Rules64.default_field_type \<and>
   cenv_field_address naiver_C_Rules64.CEnvInstance = naiver_C_Rules64.default_field_address"
  by (simp add: naiver_C_Rules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch64.ptr_size_def)

lemma naive_C_Rules32_default_env_fields:
  "cenv_ptr_size naive_C_Rules32.CEnvInstance = 4 \<and>
   cenv_sizeof_struct_type naive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type naive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type naive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type naive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address naive_C_Rules32.CEnvInstance = naive_C_Rules32.default_variable_address \<and>
   cenv_variable_type naive_C_Rules32.CEnvInstance = naive_C_Rules32.default_variable_type \<and>
   cenv_field_type naive_C_Rules32.CEnvInstance = naive_C_Rules32.default_field_type \<and>
   cenv_field_address naive_C_Rules32.CEnvInstance = naive_C_Rules32.default_field_address"
  by (simp add: naive_C_Rules32.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch32.ptr_size_def)

lemma naive_C_Rules64_default_env_fields:
  "cenv_ptr_size naive_C_Rules64.CEnvInstance = 8 \<and>
   cenv_sizeof_struct_type naive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type naive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type naive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type naive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address naive_C_Rules64.CEnvInstance = naive_C_Rules64.default_variable_address \<and>
   cenv_variable_type naive_C_Rules64.CEnvInstance = naive_C_Rules64.default_variable_type \<and>
   cenv_field_type naive_C_Rules64.CEnvInstance = naive_C_Rules64.default_field_type \<and>
   cenv_field_address naive_C_Rules64.CEnvInstance = naive_C_Rules64.default_field_address"
  by (simp add: naive_C_Rules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch64.ptr_size_def)

lemma Snaive_C_Rules32_default_env_fields:
  "cenv_ptr_size Snaive_C_Rules32.CEnvInstance = 4 \<and>
   cenv_sizeof_struct_type Snaive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type Snaive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type Snaive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type Snaive_C_Rules32.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address Snaive_C_Rules32.CEnvInstance = Snaive_C_Rules32.default_variable_address \<and>
   cenv_variable_type Snaive_C_Rules32.CEnvInstance = Snaive_C_Rules32.default_variable_type \<and>
   cenv_field_type Snaive_C_Rules32.CEnvInstance = Snaive_C_Rules32.default_field_type \<and>
   cenv_field_address Snaive_C_Rules32.CEnvInstance = Snaive_C_Rules32.default_field_address"
  by (simp add: Snaive_C_Rules32.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch32.ptr_size_def)

lemma Snaive_C_Rules64_default_env_fields:
  "cenv_ptr_size Snaive_C_Rules64.CEnvInstance = 8 \<and>
   cenv_sizeof_struct_type Snaive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_union_type Snaive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_enum_type Snaive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_sizeof_alias_type Snaive_C_Rules64.CEnvInstance = (\<lambda>_. None) \<and>
   cenv_variable_address Snaive_C_Rules64.CEnvInstance = Snaive_C_Rules64.default_variable_address \<and>
   cenv_variable_type Snaive_C_Rules64.CEnvInstance = Snaive_C_Rules64.default_variable_type \<and>
   cenv_field_type Snaive_C_Rules64.CEnvInstance = Snaive_C_Rules64.default_field_type \<and>
   cenv_field_address Snaive_C_Rules64.CEnvInstance = Snaive_C_Rules64.default_field_address"
  by (simp add: sizeof_front_end_type_with_env_def Snaive_C_Rules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def Arch64.ptr_size_def)

interpretation scalar64: CEnv Snaive_C_Rules64.CEnvInstance .
interpretation explicit_program: CEnv "emptyCEnvOfPtrSize 4" .

context includes simplec_c_notation
begin

lemma scalar_default_notation:
  "scalar64.eval_addr_expr (RE_addr_of (LE_var ''x'')) = (Snaive_C_Rules64.default_variable_address ''x'')"
  by (simp add: sizeof_front_end_type_with_env_def Snaive_C_Rules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def
    eval_addr_expr_with_env_def)

lemma explicit_program_does_not_change_default:
  "explicit_program.sizeof_front_end_type FET_ptr = 4 \<and>
   scalar64.sizeof_front_end_type FET_ptr = 8"
  by (simp add: sizeof_front_end_type_with_env_def emptyCEnvOfPtrSize_def Snaive_C_Rules64.CEnvInstance_def
    ArchDefaultCEnv.CEnvInstance_def Arch64.ptr_size_def)

end

locale DefaultConsumer = CEnv Snaive_C_Rules64.CEnvInstance
context DefaultConsumer
begin
context includes simplec_c_notation
begin

lemma scalar_without_program_def:
  "sizeof(PTR) = 8"
  "&(''x'') = (Snaive_C_Rules64.default_variable_address ''x'')"
  by (simp_all add: sizeof_front_end_type_with_env_def Snaive_C_Rules64.CEnvInstance_def ArchDefaultCEnv.CEnvInstance_def
    Arch64.ptr_size_def eval_addr_expr_with_env_def)

end
end

lemma equality_marker_is_only_true: "should_be_equal (0::int) 1"
  by (simp add: should_be_equal_def)

text \<open>These interpretations prove that the actual memory/Arch/Endian
assemblies satisfy their inherited interfaces without any CEnv. The literal
families are empty: this tests the existing literal contract, not a concrete pool.\<close>
interpretation source_memory: Assertion.SL by unfold_locales

interpretation diagnostic32: CRules32_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic64: CRules64_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_naive32: naive_C_Rules32_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_naive64: naive_C_Rules64_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_snaive32: Snaive_C_Rules32_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)
interpretation diagnostic_snaive64: Snaive_C_Rules64_Internal
  "\<lambda>_. {}" "\<lambda>_ _. {}"
  by unfold_locales (auto simp: Proper_def respectful_def DerivedNamesSig.derivable1_def DerivedNamesSig.sepcon_def)


end
