import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance matrix_equal_gmp_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.mpz_cmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL zl : Int,
ALL zr : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32)))
(fun ((left, right) : Int × Int) =>
  ((store_Z left zl)
  ** (store_Z right zr)))
(fun ((left, right) : Int × Int) (retval : Int) =>
  ((“ (zl > zr) ” &&
  “ (retval > (0 : Int)) ”
  &&  (store_Z left zl)
  ** (store_Z right zr))
  ||
  (“ (zl = zr) ” &&
  “ (retval = (0 : Int)) ”
  &&  (store_Z left zl)
  ** (store_Z right zr))
  ||
  (“ (zl < zr) ” &&
  “ (retval < (0 : Int)) ”
  &&  (store_Z left zl)
  ** (store_Z right zr)))) F)

noncomputable def FnPtrSpec.mpz_cmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mpz_cmp" ) ) (Specs.mpz_cmp.default (programVariables := programVariables))

noncomputable def Specs.matrix_equal_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  ((“ (retval = (0 : Int)) ” &&
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries))
  ||
  (“ (retval = 1) ” &&
  “ (matrix_eq_on rows cols left_matrix right_matrix) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)))) F)

noncomputable def FnPtrSpec.matrix_equal_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "matrix_equal_gmp" ) ) (Specs.matrix_equal_gmp.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program_spec
