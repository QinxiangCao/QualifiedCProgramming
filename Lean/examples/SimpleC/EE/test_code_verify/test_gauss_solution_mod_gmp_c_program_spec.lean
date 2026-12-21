import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_ownership_model
import SimpleC.EE.test_code_verify.gmp_matrix_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model SimpleC.EE.test_code_verify.gmp_matrix_model SimpleC.EE.test_code_verify.gmp_ownership_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance test_gauss_solution_mod_gmp_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.gauss_solve_mod_gmp.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M0 : matrix,
ALL l : (List Int),
ALL lx : (List Int),
ALL zp : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic (CT_int Signed I32)))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) =>
  (“ (aug ≠ (0 : Int)) ” &&
  “ (x ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ x) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((@Zlength Int) (lx)) = n) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array x n lx)))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) (retval : Int) =>
  ((EX M2 : matrix, EX l2 : (List Int), EX lx2 : (List Int), EX X : vector,
  “ (rep_matrix l2 n (n + 1) M2) ” &&
  “ (retval = (0 : Int)) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l2)
  ** (mpz_array x n lx2))
  ||
  (EX M2_2 : matrix, EX l2_2 : (List Int), EX lx2_2 : (List Int), EX X_2 : vector,
  “ (rep_matrix l2_2 n (n + 1) M2_2) ” &&
  “ (retval = 1) ” &&
  “ (rep_vector lx2_2 n X_2) ” &&
  “ (gauss_success zp n M0 X_2) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l2_2)
  ** (mpz_array x n lx2_2)))) F)

noncomputable def FnPtrSpec.gauss_solve_mod_gmp.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "gauss_solve_mod_gmp" ) ) (Specs.gauss_solve_mod_gmp.low_level_spec (programVariables := programVariables))

noncomputable def Specs.test_gauss_solution_mod_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M0 : matrix,
ALL l : (List Int),
ALL zp : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool))
(fun ((n, (p, aug)) : Int × Int × Int) =>
  (“ (p ≠ (0 : Int)) ” &&
  “ (aug ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (2 <= zp) ” &&
  “ ( AUXLib.Prime.prime  zp) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)))
(fun ((n, (p, aug)) : Int × Int × Int) (retval : Int) =>
  ((EX X : vector,
  “ (retval = 1) ” &&
  “ (gauss_success zp n M0 X) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l))
  ||
  (“ (retval = (0 : Int)) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)))) F)

noncomputable def FnPtrSpec.test_gauss_solution_mod_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "test_gauss_solution_mod_gmp" ) ) (Specs.test_gauss_solution_mod_gmp.default (programVariables := programVariables))

noncomputable def Specs.free_matrix_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "free_matrix_gmp" ) ) (Specs.free_matrix_gmp.default (programVariables := programVariables))

noncomputable def Specs.check_solution_mod_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool)) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M0 : matrix,
ALL solution : vector,
ALL l : (List Int),
ALL solution_entries : (List Int),
ALL zp : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_basic CT_bool))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) =>
  (“ (p ≠ (0 : Int)) ” &&
  “ ((0 : Int) < zp) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((n > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ ((n > (0 : Int)) -> (x ≠ (0 : Int))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((n * mpz_sizeof) <= UINT_MAX) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array x n solution_entries)))
(fun ((n, (p, (aug, x))) : Int × Int × Int × Int) (retval : Int) =>
  ((“ (retval = 1) ” &&
  “ (aug_solution_mod zp n M0 solution) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array x n solution_entries))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ ¬((aug_solution_mod zp n M0 solution)) ” &&
  “ (rep_matrix l n (n + 1) M0) ” &&
  “ (mat_mod zp n (n + 1) M0) ” &&
  “ (rep_vector solution_entries n solution) ”
  &&  (store_Z p zp)
  ** (mpz_array aug (n * (n + 1)) l)
  ** (mpz_array x n solution_entries)))) F)

noncomputable def FnPtrSpec.check_solution_mod_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "check_solution_mod_gmp" ) ) (Specs.check_solution_mod_gmp.default (programVariables := programVariables))

noncomputable def Specs.copy_matrix_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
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
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "copy_matrix_gmp" ) ) (Specs.copy_matrix_gmp.default (programVariables := programVariables))

noncomputable def Specs.create_matrix_gmp.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0))) :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL row_count : Int,
ALL column_count : Int,
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "__mpz_struct") 0)))
(fun ((rows, cols) : Int × Int) =>
  (“ (rows = row_count) ” &&
  “ (cols = column_count) ” &&
  “ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ”
  &&  emp))
(fun ((rows, cols) : Int × Int) (retval : Int) =>
  ((EX entries : (List Int),
  “ ((row_count * column_count) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array retval (row_count * column_count) entries))
  ||
  (EX entries_2 : (List Int),
  “ ((row_count * column_count) = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (((@Zlength Int) (entries_2)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries_2) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array retval (row_count * column_count) entries_2)))) F)

noncomputable def FnPtrSpec.create_matrix_gmp.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "create_matrix_gmp" ) ) (Specs.create_matrix_gmp.default (programVariables := programVariables))

end SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_c_program_spec
