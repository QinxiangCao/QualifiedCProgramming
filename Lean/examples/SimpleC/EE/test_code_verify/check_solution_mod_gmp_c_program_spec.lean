import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_header_model
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_header_model
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance check_solution_mod_gmp_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def Specs.mod_norm_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL input_value : Int,
ALL modulus : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, (value, p)) : Int × Int × Int) =>
  (“ (result ≠ (0 : Int)) ” &&
  “ (modulus > (0 : Int)) ”
  &&  (store_Z result old)
  ** (store_Z value input_value)
  ** (store_Z p modulus)))
(fun ((result, (value, p)) : Int × Int × Int) (_ : Unit) =>
  (EX normalized_value : Int,
  “ (mod_norm_spec modulus input_value normalized_value) ”
  &&  (store_Z result normalized_value)
  ** (store_Z value input_value)
  ** (store_Z p modulus))) F)

noncomputable def FnPtrSpec.mod_norm_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mod_norm_gmp" ) ) (Specs.mod_norm_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.mpz_cmp.neq [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL left_value : Int,
ALL right_value : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32)))
(fun ((a, b) : Int × Int) =>
  ((store_Z a left_value)
  ** (store_Z b right_value)))
(fun ((a, b) : Int × Int) (retval : Int) =>
  ((“ (left_value < right_value) ” &&
  “ (retval = (-1)) ”
  &&  (store_Z a left_value)
  ** (store_Z b right_value))
  ||
  (“ (left_value = right_value) ” &&
  “ (retval = (0 : Int)) ”
  &&  (store_Z a left_value)
  ** (store_Z b right_value))
  ||
  (“ (left_value > right_value) ” &&
  “ (retval = 1) ”
  &&  (store_Z a left_value)
  ** (store_Z b right_value)))) F)

noncomputable def FnPtrSpec.mpz_cmp.neq [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_cmp" ) ) (Specs.mpz_cmp.neq (programVariables := programVariables))

noncomputable def Specs.mpz_add.r_eq_a [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL left_value : Int,
ALL right_value : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, (a, b)) : Int × Int × Int) =>
  (“ (result = a) ”
  &&  (store_Z a left_value)
  ** (store_Z b right_value)))
(fun ((result, (a, b)) : Int × Int × Int) (_ : Unit) =>
  ((store_Z a (left_value + right_value))
  ** (store_Z b right_value))) F)

noncomputable def FnPtrSpec.mpz_add.r_eq_a [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_add" ) ) (Specs.mpz_add.r_eq_a (programVariables := programVariables))

noncomputable def Specs.mpz_mul.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL left_value : Int,
ALL right_value : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((result, (a, b)) : Int × Int × Int) =>
  ((store_Z result old)
  ** (store_Z a left_value)
  ** (store_Z b right_value)))
(fun ((result, (a, b)) : Int × Int × Int) (_ : Unit) =>
  ((store_Z result (left_value * right_value))
  ** (store_Z a left_value)
  ** (store_Z b right_value))) F)

noncomputable def FnPtrSpec.mpz_mul.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_mul" ) ) (Specs.mpz_mul.default (programVariables := programVariables))

noncomputable def Specs.mpz_set_ui.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Unsigned I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL old : Int,
ALL value_value : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Unsigned I32))], (CT_basic CT_void))
(fun ((result, value) : Int × Int) =>
  (“ (value = value_value) ” &&
  “ ((0 : Int) <= value_value) ”
  &&  (store_Z result old)))
(fun ((result, value) : Int × Int) (_ : Unit) =>
  ((store_Z result value_value))) F)

noncomputable def FnPtrSpec.mpz_set_ui.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_set_ui" ) ) (Specs.mpz_set_ui.default (programVariables := programVariables))

noncomputable def Specs.mpz_clear.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL value : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  ((store_Z x value)))
(fun (x : Int) (_ : Unit) =>
  (EX size : Int, EX capacity : Int, EX limbs_ptr : Int,
  ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr)))) F)

noncomputable def FnPtrSpec.mpz_clear.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_clear" ) ) (Specs.mpz_clear.default (programVariables := programVariables))

noncomputable def Specs.mpz_init.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  (((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)))
(fun (x : Int) (_ : Unit) =>
  ((store_Z x (0 : Int)))) F)

noncomputable def FnPtrSpec.mpz_init.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_init" ) ) (Specs.mpz_init.default (programVariables := programVariables))

noncomputable def Specs.check_solution_mod_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL original_matrix : matrix,
ALL solution : vector,
ALL original_entries : (List Int),
ALL solution_entries : (List Int),
ALL modulus : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) =>
  (“ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < modulus) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) (retval : Int) =>
  ((“ (retval = 1) ” &&
  “ (aug_solution_mod modulus n original_matrix solution) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ ¬((aug_solution_mod modulus n original_matrix solution)) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array x n solution_entries)))) F)

noncomputable def FnPtrSpec.check_solution_mod_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "check_solution_mod_gmp" ) ) (Specs.check_solution_mod_gmp.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.check_solution_mod_gmp_c_program_spec
