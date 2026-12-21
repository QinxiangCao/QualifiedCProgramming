import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance test_row_roundtrip_mod_gmp_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.row_elim_mod_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M : matrix,
ALL entries : (List Int),
ALL modulus : Int,
ALL factor_value : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((n, (p, (aug, (pivot, (target, factor))))) : Int × Int × Int × Int × Int × Int) =>
  (“ (aug ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= pivot) ” &&
  “ (pivot < n) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target < n) ” &&
  “ (pivot ≠ target) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ” &&
  “ (rep_matrix entries n (n + 1) M) ” &&
  “ (mat_mod modulus n (n + 1) M) ”
  &&  (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) entries)))
(fun ((n, (p, (aug, (pivot, (target, factor))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX eliminated_matrix : matrix, EX result_entries : (List Int),
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (M) (pivot) (target) (factor_value))) ” &&
  “ (rep_matrix result_entries n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ”
  &&  (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) result_entries))) F)

noncomputable def FnPtrSpec.row_elim_mod_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "row_elim_mod_gmp" ) ) (Specs.row_elim_mod_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.row_scale_mod_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M : matrix,
ALL entries : (List Int),
ALL modulus : Int,
ALL factor_value : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((n, (p, (aug, (row, factor)))) : Int × Int × Int × Int × Int) =>
  (“ (aug ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row) ” &&
  “ (row < n) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ” &&
  “ (rep_matrix entries n (n + 1) M) ” &&
  “ (mat_mod modulus n (n + 1) M) ”
  &&  (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) entries)))
(fun ((n, (p, (aug, (row, factor)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX scaled_matrix : matrix, EX result_entries : (List Int),
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (M) (row) (factor_value))) ” &&
  “ (rep_matrix result_entries n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ”
  &&  (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) result_entries))) F)

noncomputable def FnPtrSpec.row_scale_mod_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "row_scale_mod_gmp" ) ) (Specs.row_scale_mod_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.row_swap_mod_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M : matrix,
ALL entries : (List Int),
ALL modulus : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((n, (p, (aug, (row1, row2)))) : Int × Int × Int × Int × Int) =>
  (“ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (rep_matrix entries n (n + 1) M) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) entries)))
(fun ((n, (p, (aug, (row1, row2)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX swapped_matrix : matrix, EX result_entries : (List Int),
  “ (swapped_matrix = (matrix_row_swap (M) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ”
  &&  (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) result_entries))) F)

noncomputable def FnPtrSpec.row_swap_mod_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "row_swap_mod_gmp" ) ) (Specs.row_swap_mod_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.mpz_clear.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_clear" ) ) (Specs.mpz_clear.default (programVariables := programVariables))

noncomputable def Specs.free_mpz_struct.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL size : Int,
ALL capacity : Int,
ALL limbs_ptr : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun (x : Int) =>
  (((&(((x) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((x) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))))
(fun (x : Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_mpz_struct.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_mpz_struct" ) ) (Specs.free_mpz_struct.default (programVariables := programVariables))

noncomputable def Specs.test_row_roundtrip_mod_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL original_matrix : matrix,
ALL original_entries : (List Int),
ALL modulus : Int,
ALL scale_value : Int,
ALL factor_value : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool))
(fun ((n, (p, (aug, (row1, (row2, (scale, factor)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n <= 256) ” &&
  “ ( AUXLib.Prime.prime  modulus) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (row1 ≠ row2) ” &&
  “ ((0 : Int) < scale_value) ” &&
  “ (scale_value < modulus) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (mat_mod modulus n (n + 1) original_matrix) ”
  &&  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)))
(fun ((n, (p, (aug, (row1, (row2, (scale, factor)))))) : Int × Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX inverse_scale_value : Int, EX inverse_factor_value : Int, EX swapped_matrix : matrix, EX scaled_matrix : matrix, EX eliminated_matrix : matrix, EX after_inverse_elimination_matrix : matrix, EX after_inverse_scale_matrix : matrix, EX restored_matrix : matrix,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (matrix_eq_on n (n + 1) restored_matrix original_matrix) ” &&
  “ (retval = 1) ”
  &&  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries))) F)

noncomputable def FnPtrSpec.test_row_roundtrip_mod_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "test_row_roundtrip_mod_gmp" ) ) (Specs.test_row_roundtrip_mod_gmp.default (programVariables := programVariables))

noncomputable def Specs.free_matrix_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL entries : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void))
(fun ((rows, (cols, matrix_2)) : Int × Int × Int) =>
  (“ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((rows * cols) > (0 : Int)) -> (matrix_2 ≠ (0 : Int))) ”
  &&  (mpz_array matrix_2 (rows * cols) entries)))
(fun ((rows, (cols, matrix_2)) : Int × Int × Int) (_ : Unit) =>
  (TT && emp )) F)

noncomputable def FnPtrSpec.free_matrix_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_matrix_gmp" ) ) (Specs.free_matrix_gmp.default (programVariables := programVariables))

noncomputable def Specs.create_inverse_coefficients_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL scale_value : Int,
ALL factor_value : Int,
ALL modulus : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))), (CT_pointer (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))], (CT_basic CT_void))
(fun ((scale, (factor, (p, (inverse_scale, inverse_factor)))) : Int × Int × Int × Int × Int) =>
  (“ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ (0 : Int)) ” &&
  “ (inverse_factor ≠ (0 : Int)) ” &&
  “ (inverse_scale ≠ inverse_factor) ” &&
  “ ( AUXLib.Prime.prime  modulus) ” &&
  “ ((0 : Int) < scale_value) ” &&
  “ (scale_value < modulus) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ”
  &&  (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z p modulus)
  ** ((inverse_scale) # Ptr |->_)
  ** ((inverse_factor) # Ptr |->_)))
(fun ((scale, (factor, (p, (inverse_scale, inverse_factor)))) : Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX inverse_scale_ptr : Int, EX inverse_factor_ptr : Int, EX inverse_scale_value : Int, EX inverse_factor_value : Int,
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ”
  &&  (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z p modulus)
  ** ((inverse_scale) # Ptr |-> (inverse_scale_ptr))
  ** ((inverse_factor) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value))) F)

noncomputable def FnPtrSpec.create_inverse_coefficients_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "create_inverse_coefficients_gmp" ) ) (Specs.create_inverse_coefficients_gmp.default (programVariables := programVariables))

noncomputable def Specs.matrix_equal_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL left_entries : (List Int),
ALL right_entries : (List Int),
ALL left_matrix : matrix,
ALL right_matrix : matrix,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool))
(fun ((rows, (cols, (left, right))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)))
(fun ((rows, (cols, (left, right))) : Int × Int × Int × Int) (retval : Int) =>
  (“ ((0 : Int) <= retval) ” &&
  “ (retval <= 1) ” &&
  “ ((retval = 1) -> (matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ ((retval = (0 : Int)) -> ¬((matrix_eq_on rows cols left_matrix right_matrix))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries))) F)

noncomputable def FnPtrSpec.matrix_equal_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "matrix_equal_gmp" ) ) (Specs.matrix_equal_gmp.default (programVariables := programVariables))

noncomputable def Specs.copy_matrix_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL source_entries : (List Int),
ALL row_count : Int,
ALL column_count : Int,
ALL source_ptr : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))
(fun ((rows, (cols, source)) : Int × Int × Int) =>
  (“ (rows = row_count) ” &&
  “ (cols = column_count) ” &&
  “ (source = source_ptr) ” &&
  “ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((rows * cols) > (0 : Int)) -> (source ≠ (0 : Int))) ”
  &&  (mpz_array source (rows * cols) source_entries)))
(fun ((rows, (cols, source)) : Int × Int × Int) (retval : Int) =>
  ((“ ((row_count * column_count) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (mpz_array source_ptr (row_count * column_count) source_entries)
  ** (mpz_array retval (row_count * column_count) source_entries))
  ||
  (“ ((row_count * column_count) = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ”
  &&  (mpz_array source_ptr (row_count * column_count) source_entries)
  ** (mpz_array retval (row_count * column_count) source_entries)))) F)

noncomputable def FnPtrSpec.copy_matrix_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "copy_matrix_gmp" ) ) (Specs.copy_matrix_gmp.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program_spec
