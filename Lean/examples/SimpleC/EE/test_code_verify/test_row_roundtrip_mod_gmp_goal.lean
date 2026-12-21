import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program
import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model
import AUXLib.Prime

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal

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

local instance test_row_roundtrip_mod_gmp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (aug ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : ( AUXLib.Prime.prime  modulus)) (PreH8 : ((0 : Int) <= row1)) (PreH9 : (row1 < n)) (PreH10 : ((0 : Int) <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 ≠ row2)) (PreH13 : ((0 : Int) < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : ((0 : Int) <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH21 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (aug ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : ( AUXLib.Prime.prime  modulus)) (PreH8 : ((0 : Int) <= row1)) (PreH9 : (row1 < n)) (PreH10 : ((0 : Int) <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 ≠ row2)) (PreH13 : ((0 : Int) < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : ((0 : Int) <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH21 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (aug ≠ (0 : Int))) (PreH5 : (scale ≠ (0 : Int))) (PreH6 : (factor ≠ (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : ( AUXLib.Prime.prime  modulus)) (PreH10 : ((0 : Int) <= row1)) (PreH11 : (row1 < n)) (PreH12 : ((0 : Int) <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 ≠ row2)) (PreH15 : ((0 : Int) < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : ((0 : Int) <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH23 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ False ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) ,
forall (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH7 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH11 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH14 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH17 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH20 : (inverse_scale_ptr ≠ (0 : Int))) (PreH21 : (inverse_factor_ptr ≠ (0 : Int))) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH23 : ((0 : Int) <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : ((0 : Int) <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH28 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH29 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH30 : ((n * (n + 1)) > (0 : Int))) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (p ≠ (0 : Int))) (PreH33 : (aug ≠ (0 : Int))) (PreH34 : (scale ≠ (0 : Int))) (PreH35 : (factor ≠ (0 : Int))) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : ( AUXLib.Prime.prime  modulus)) (PreH39 : ((0 : Int) <= row1)) (PreH40 : (row1 < n)) (PreH41 : ((0 : Int) <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 ≠ row2)) (PreH44 : ((0 : Int) < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : ((0 : Int) <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : ((0 : Int) <= (n * (n + 1)))) (PreH49 : ((n * (n + 1)) <= INT_MAX)) (PreH50 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH52 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "result" ) )) # Bool |->_)
  ** (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) ,
forall (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH7 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH11 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH14 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH17 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH20 : (inverse_scale_ptr ≠ (0 : Int))) (PreH21 : (inverse_factor_ptr ≠ (0 : Int))) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH23 : ((0 : Int) <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : ((0 : Int) <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH28 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH29 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH30 : ((n * (n + 1)) > (0 : Int))) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (p ≠ (0 : Int))) (PreH33 : (aug ≠ (0 : Int))) (PreH34 : (scale ≠ (0 : Int))) (PreH35 : (factor ≠ (0 : Int))) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : ( AUXLib.Prime.prime  modulus)) (PreH39 : ((0 : Int) <= row1)) (PreH40 : (row1 < n)) (PreH41 : ((0 : Int) <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 ≠ row2)) (PreH44 : ((0 : Int) < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : ((0 : Int) <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : ((0 : Int) <= (n * (n + 1)))) (PreH49 : ((n * (n + 1)) <= INT_MAX)) (PreH50 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH52 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "result" ) )) # Bool |->_)
  ** (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "result" ) )) # Bool |-> (retval_2))
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def test_row_roundtrip_mod_gmp_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "result" ) )) # Bool |-> (retval_2))
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def test_row_roundtrip_mod_gmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  EX inverse_scale_value_2 : Int, EX inverse_factor_value_2 : Int, EX swapped_matrix_3 : matrix, EX scaled_matrix_3 : matrix, EX eliminated_matrix_3 : matrix, EX after_inverse_elimination_matrix_2 : matrix, EX after_inverse_scale_matrix_2 : matrix, EX restored_matrix_2 : matrix,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2) ” &&
  “ ((0 : Int) <= inverse_factor_value_2) ” &&
  “ (inverse_factor_value_2 < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value_2) modulus) = (0 : Int)) ” &&
  “ (swapped_matrix_3 = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (scaled_matrix_3 = (matrix_row_scale_mod (modulus) (swapped_matrix_3) (row1) (scale_value))) ” &&
  “ (eliminated_matrix_3 = (matrix_row_elim_mod (modulus) (scaled_matrix_3) (row1) (row2) (factor_value))) ” &&
  “ (after_inverse_elimination_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix_3) (row1) (row2) (inverse_factor_value_2))) ” &&
  “ (after_inverse_scale_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix_2) (row1) (inverse_scale_value_2))) ” &&
  “ (restored_matrix_2 = (matrix_row_swap (after_inverse_scale_matrix_2) (row1) (row2))) ” &&
  “ (matrix_eq_on n (n + 1) restored_matrix_2 original_matrix) ” &&
  “ (retval_2 = 1) ”
  &&  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  TT && emp 
|--
  EX inverse_scale_value_2 : Int, EX inverse_factor_value_2 : Int,
  “ (mod_inverse_spec modulus scale_value inverse_scale_value_2) ” &&
  “ ((0 : Int) <= inverse_factor_value_2) ” &&
  “ (inverse_factor_value_2 < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value_2) modulus) = (0 : Int)) ” &&
  “ (matrix_eq_on n (n + 1) (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value_2))) (row1) (inverse_scale_value_2))) (row1) (row2)) original_matrix) ” &&
  “ (retval_2 = 1) ”
  &&  emp
)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) ,
forall (PreH1 : (p ≠ (0 : Int))) (PreH2 : (aug ≠ (0 : Int))) (PreH3 : (scale ≠ (0 : Int))) (PreH4 : (factor ≠ (0 : Int))) (PreH5 : (2 <= n)) (PreH6 : (n <= 256)) (PreH7 : ( AUXLib.Prime.prime  modulus)) (PreH8 : ((0 : Int) <= row1)) (PreH9 : (row1 < n)) (PreH10 : ((0 : Int) <= row2)) (PreH11 : (row2 < n)) (PreH12 : (row1 ≠ row2)) (PreH13 : ((0 : Int) < scale_value)) (PreH14 : (scale_value < modulus)) (PreH15 : ((0 : Int) <= factor_value)) (PreH16 : (factor_value < modulus)) (PreH17 : ((0 : Int) <= (n * (n + 1)))) (PreH18 : ((n * (n + 1)) <= INT_MAX)) (PreH19 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH20 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH21 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (n = n) ” &&
  “ ((n + 1) = (n + 1)) ” &&
  “ (aug = aug) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (aug ≠ (0 : Int))) (PreH5 : (scale ≠ (0 : Int))) (PreH6 : (factor ≠ (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : ( AUXLib.Prime.prime  modulus)) (PreH10 : ((0 : Int) <= row1)) (PreH11 : (row1 < n)) (PreH12 : ((0 : Int) <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 ≠ row2)) (PreH15 : ((0 : Int) < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : ((0 : Int) <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH23 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ” &&
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (scale ≠ (0 : Int))) (PreH12 : (factor ≠ (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : ( AUXLib.Prime.prime  modulus)) (PreH16 : ((0 : Int) <= row1)) (PreH17 : (row1 < n)) (PreH18 : ((0 : Int) <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 ≠ row2)) (PreH21 : ((0 : Int) < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : ((0 : Int) <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : ((0 : Int) <= (n * (n + 1)))) (PreH26 : ((n * (n + 1)) <= INT_MAX)) (PreH27 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH29 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ”
)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (scale ≠ (0 : Int))) (PreH12 : (factor ≠ (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : ( AUXLib.Prime.prime  modulus)) (PreH16 : ((0 : Int) <= row1)) (PreH17 : (row1 < n)) (PreH18 : ((0 : Int) <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 ≠ row2)) (PreH21 : ((0 : Int) < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : ((0 : Int) <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : ((0 : Int) <= (n * (n + 1)))) (PreH26 : ((n * (n + 1)) <= INT_MAX)) (PreH27 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH29 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (scale ≠ (0 : Int))) (PreH12 : (factor ≠ (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : ( AUXLib.Prime.prime  modulus)) (PreH16 : ((0 : Int) <= row1)) (PreH17 : (row1 < n)) (PreH18 : ((0 : Int) <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 ≠ row2)) (PreH21 : ((0 : Int) < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : ((0 : Int) <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : ((0 : Int) <= (n * (n + 1)))) (PreH26 : ((n * (n + 1)) <= INT_MAX)) (PreH27 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH29 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : ((n * (n + 1)) > (0 : Int))) (PreH8 : (retval ≠ (0 : Int))) (PreH9 : (p ≠ (0 : Int))) (PreH10 : (aug ≠ (0 : Int))) (PreH11 : (scale ≠ (0 : Int))) (PreH12 : (factor ≠ (0 : Int))) (PreH13 : (2 <= n)) (PreH14 : (n <= 256)) (PreH15 : ( AUXLib.Prime.prime  modulus)) (PreH16 : ((0 : Int) <= row1)) (PreH17 : (row1 < n)) (PreH18 : ((0 : Int) <= row2)) (PreH19 : (row2 < n)) (PreH20 : (row1 ≠ row2)) (PreH21 : ((0 : Int) < scale_value)) (PreH22 : (scale_value < modulus)) (PreH23 : ((0 : Int) <= factor_value)) (PreH24 : (factor_value < modulus)) (PreH25 : ((0 : Int) <= (n * (n + 1)))) (PreH26 : ((n * (n + 1)) <= INT_MAX)) (PreH27 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH28 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH29 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((( &( "inverse_factor" ) )) # Ptr |->_)
  ** ((( &( "inverse_scale" ) )) # Ptr |->_)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (retval : Int) ,
forall (PreH1 : ((n * (n + 1)) > (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (p ≠ (0 : Int))) (PreH4 : (aug ≠ (0 : Int))) (PreH5 : (scale ≠ (0 : Int))) (PreH6 : (factor ≠ (0 : Int))) (PreH7 : (2 <= n)) (PreH8 : (n <= 256)) (PreH9 : ( AUXLib.Prime.prime  modulus)) (PreH10 : ((0 : Int) <= row1)) (PreH11 : (row1 < n)) (PreH12 : ((0 : Int) <= row2)) (PreH13 : (row2 < n)) (PreH14 : (row1 ≠ row2)) (PreH15 : ((0 : Int) < scale_value)) (PreH16 : (scale_value < modulus)) (PreH17 : ((0 : Int) <= factor_value)) (PreH18 : (factor_value < modulus)) (PreH19 : ((0 : Int) <= (n * (n + 1)))) (PreH20 : ((n * (n + 1)) <= INT_MAX)) (PreH21 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH22 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH23 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
|--
  “ (scale ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_factor" ) ) ≠ (0 : Int)) ” &&
  “ (( &( "inverse_scale" ) ) ≠ ( &( "inverse_factor" ) )) ” &&
  “ ( AUXLib.Prime.prime  modulus) ” &&
  “ ((0 : Int) < scale_value) ” &&
  “ (scale_value < modulus) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z p modulus)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure (programVariables := programVariables) -> test_row_roundtrip_mod_gmp_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) ,
forall (PreH1 : (inverse_scale_ptr ≠ (0 : Int))) (PreH2 : (inverse_factor_ptr ≠ (0 : Int))) (PreH3 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH4 : ((0 : Int) <= inverse_scale_value)) (PreH5 : (inverse_scale_value < modulus)) (PreH6 : ((0 : Int) <= inverse_factor_value)) (PreH7 : (inverse_factor_value < modulus)) (PreH8 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH9 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH10 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH11 : ((n * (n + 1)) > (0 : Int))) (PreH12 : (retval ≠ (0 : Int))) (PreH13 : (p ≠ (0 : Int))) (PreH14 : (aug ≠ (0 : Int))) (PreH15 : (scale ≠ (0 : Int))) (PreH16 : (factor ≠ (0 : Int))) (PreH17 : (2 <= n)) (PreH18 : (n <= 256)) (PreH19 : ( AUXLib.Prime.prime  modulus)) (PreH20 : ((0 : Int) <= row1)) (PreH21 : (row1 < n)) (PreH22 : ((0 : Int) <= row2)) (PreH23 : (row2 < n)) (PreH24 : (row1 ≠ row2)) (PreH25 : ((0 : Int) < scale_value)) (PreH26 : (scale_value < modulus)) (PreH27 : ((0 : Int) <= factor_value)) (PreH28 : (factor_value < modulus)) (PreH29 : ((0 : Int) <= (n * (n + 1)))) (PreH30 : ((n * (n + 1)) <= INT_MAX)) (PreH31 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH32 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH33 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (mpz_array retval (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (mpz_array retval (n * (n + 1)) original_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH2 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH3 : (inverse_scale_ptr ≠ (0 : Int))) (PreH4 : (inverse_factor_ptr ≠ (0 : Int))) (PreH5 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH6 : ((0 : Int) <= inverse_scale_value)) (PreH7 : (inverse_scale_value < modulus)) (PreH8 : ((0 : Int) <= inverse_factor_value)) (PreH9 : (inverse_factor_value < modulus)) (PreH10 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH11 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH12 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH13 : ((n * (n + 1)) > (0 : Int))) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : (scale ≠ (0 : Int))) (PreH18 : (factor ≠ (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n <= 256)) (PreH21 : ( AUXLib.Prime.prime  modulus)) (PreH22 : ((0 : Int) <= row1)) (PreH23 : (row1 < n)) (PreH24 : ((0 : Int) <= row2)) (PreH25 : (row2 < n)) (PreH26 : (row1 ≠ row2)) (PreH27 : ((0 : Int) < scale_value)) (PreH28 : (scale_value < modulus)) (PreH29 : ((0 : Int) <= factor_value)) (PreH30 : (factor_value < modulus)) (PreH31 : ((0 : Int) <= (n * (n + 1)))) (PreH32 : ((n * (n + 1)) <= INT_MAX)) (PreH33 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH34 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH35 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) swapped_matrix) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH9 : (inverse_scale_ptr ≠ (0 : Int))) (PreH10 : (inverse_factor_ptr ≠ (0 : Int))) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH12 : ((0 : Int) <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : ((0 : Int) <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH17 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH18 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (p ≠ (0 : Int))) (PreH22 : (aug ≠ (0 : Int))) (PreH23 : (scale ≠ (0 : Int))) (PreH24 : (factor ≠ (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : ( AUXLib.Prime.prime  modulus)) (PreH28 : ((0 : Int) <= row1)) (PreH29 : (row1 < n)) (PreH30 : ((0 : Int) <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 ≠ row2)) (PreH33 : ((0 : Int) < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : ((0 : Int) <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : ((0 : Int) <= (n * (n + 1)))) (PreH38 : ((n * (n + 1)) <= INT_MAX)) (PreH39 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH41 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) swapped_matrix) ”
)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH9 : (inverse_scale_ptr ≠ (0 : Int))) (PreH10 : (inverse_factor_ptr ≠ (0 : Int))) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH12 : ((0 : Int) <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : ((0 : Int) <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH17 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH18 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (p ≠ (0 : Int))) (PreH22 : (aug ≠ (0 : Int))) (PreH23 : (scale ≠ (0 : Int))) (PreH24 : (factor ≠ (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : ( AUXLib.Prime.prime  modulus)) (PreH28 : ((0 : Int) <= row1)) (PreH29 : (row1 < n)) (PreH30 : ((0 : Int) <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 ≠ row2)) (PreH33 : ((0 : Int) < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : ((0 : Int) <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : ((0 : Int) <= (n * (n + 1)))) (PreH38 : ((n * (n + 1)) <= INT_MAX)) (PreH39 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH41 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) swapped_matrix) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) ,
forall (PreH1 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH2 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH3 : (inverse_scale_ptr ≠ (0 : Int))) (PreH4 : (inverse_factor_ptr ≠ (0 : Int))) (PreH5 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH6 : ((0 : Int) <= inverse_scale_value)) (PreH7 : (inverse_scale_value < modulus)) (PreH8 : ((0 : Int) <= inverse_factor_value)) (PreH9 : (inverse_factor_value < modulus)) (PreH10 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH11 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH12 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH13 : ((n * (n + 1)) > (0 : Int))) (PreH14 : (retval ≠ (0 : Int))) (PreH15 : (p ≠ (0 : Int))) (PreH16 : (aug ≠ (0 : Int))) (PreH17 : (scale ≠ (0 : Int))) (PreH18 : (factor ≠ (0 : Int))) (PreH19 : (2 <= n)) (PreH20 : (n <= 256)) (PreH21 : ( AUXLib.Prime.prime  modulus)) (PreH22 : ((0 : Int) <= row1)) (PreH23 : (row1 < n)) (PreH24 : ((0 : Int) <= row2)) (PreH25 : (row2 < n)) (PreH26 : (row1 ≠ row2)) (PreH27 : ((0 : Int) < scale_value)) (PreH28 : (scale_value < modulus)) (PreH29 : ((0 : Int) <= factor_value)) (PreH30 : (factor_value < modulus)) (PreH31 : ((0 : Int) <= (n * (n + 1)))) (PreH32 : ((n * (n + 1)) <= INT_MAX)) (PreH33 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH34 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH35 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z scale scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (scale ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= scale_value) ” &&
  “ (scale_value < modulus) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (mat_mod modulus n (n + 1) swapped_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (mpz_array retval (n * (n + 1)) result_entries)
  ** (store_Z factor factor_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure (programVariables := programVariables) -> test_row_roundtrip_mod_gmp_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) ,
forall (PreH1 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH2 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH3 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH4 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH5 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH6 : (inverse_scale_ptr ≠ (0 : Int))) (PreH7 : (inverse_factor_ptr ≠ (0 : Int))) (PreH8 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH9 : ((0 : Int) <= inverse_scale_value)) (PreH10 : (inverse_scale_value < modulus)) (PreH11 : ((0 : Int) <= inverse_factor_value)) (PreH12 : (inverse_factor_value < modulus)) (PreH13 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH14 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH15 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH16 : ((n * (n + 1)) > (0 : Int))) (PreH17 : (retval ≠ (0 : Int))) (PreH18 : (p ≠ (0 : Int))) (PreH19 : (aug ≠ (0 : Int))) (PreH20 : (scale ≠ (0 : Int))) (PreH21 : (factor ≠ (0 : Int))) (PreH22 : (2 <= n)) (PreH23 : (n <= 256)) (PreH24 : ( AUXLib.Prime.prime  modulus)) (PreH25 : ((0 : Int) <= row1)) (PreH26 : (row1 < n)) (PreH27 : ((0 : Int) <= row2)) (PreH28 : (row2 < n)) (PreH29 : (row1 ≠ row2)) (PreH30 : ((0 : Int) < scale_value)) (PreH31 : (scale_value < modulus)) (PreH32 : ((0 : Int) <= factor_value)) (PreH33 : (factor_value < modulus)) (PreH34 : ((0 : Int) <= (n * (n + 1)))) (PreH35 : ((n * (n + 1)) <= INT_MAX)) (PreH36 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH37 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH38 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z scale scale_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_2)
  ** (store_Z factor factor_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (factor ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (row1 ≠ row2) ” &&
  “ ((0 : Int) <= factor_value) ” &&
  “ (factor_value < modulus) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (store_Z factor factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_2)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) ,
forall (PreH1 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH2 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH3 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH4 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH5 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH6 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH7 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH8 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH9 : (inverse_scale_ptr ≠ (0 : Int))) (PreH10 : (inverse_factor_ptr ≠ (0 : Int))) (PreH11 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH12 : ((0 : Int) <= inverse_scale_value)) (PreH13 : (inverse_scale_value < modulus)) (PreH14 : ((0 : Int) <= inverse_factor_value)) (PreH15 : (inverse_factor_value < modulus)) (PreH16 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH17 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH18 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH19 : ((n * (n + 1)) > (0 : Int))) (PreH20 : (retval ≠ (0 : Int))) (PreH21 : (p ≠ (0 : Int))) (PreH22 : (aug ≠ (0 : Int))) (PreH23 : (scale ≠ (0 : Int))) (PreH24 : (factor ≠ (0 : Int))) (PreH25 : (2 <= n)) (PreH26 : (n <= 256)) (PreH27 : ( AUXLib.Prime.prime  modulus)) (PreH28 : ((0 : Int) <= row1)) (PreH29 : (row1 < n)) (PreH30 : ((0 : Int) <= row2)) (PreH31 : (row2 < n)) (PreH32 : (row1 ≠ row2)) (PreH33 : ((0 : Int) < scale_value)) (PreH34 : (scale_value < modulus)) (PreH35 : ((0 : Int) <= factor_value)) (PreH36 : (factor_value < modulus)) (PreH37 : ((0 : Int) <= (n * (n + 1)))) (PreH38 : ((n * (n + 1)) <= INT_MAX)) (PreH39 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH40 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH41 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_3)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (row1 ≠ row2) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_3)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH3 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH4 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH5 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH6 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH7 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH8 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH9 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH10 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH11 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH12 : (inverse_scale_ptr ≠ (0 : Int))) (PreH13 : (inverse_factor_ptr ≠ (0 : Int))) (PreH14 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH15 : ((0 : Int) <= inverse_scale_value)) (PreH16 : (inverse_scale_value < modulus)) (PreH17 : ((0 : Int) <= inverse_factor_value)) (PreH18 : (inverse_factor_value < modulus)) (PreH19 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH20 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH21 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH22 : ((n * (n + 1)) > (0 : Int))) (PreH23 : (retval ≠ (0 : Int))) (PreH24 : (p ≠ (0 : Int))) (PreH25 : (aug ≠ (0 : Int))) (PreH26 : (scale ≠ (0 : Int))) (PreH27 : (factor ≠ (0 : Int))) (PreH28 : (2 <= n)) (PreH29 : (n <= 256)) (PreH30 : ( AUXLib.Prime.prime  modulus)) (PreH31 : ((0 : Int) <= row1)) (PreH32 : (row1 < n)) (PreH33 : ((0 : Int) <= row2)) (PreH34 : (row2 < n)) (PreH35 : (row1 ≠ row2)) (PreH36 : ((0 : Int) < scale_value)) (PreH37 : (scale_value < modulus)) (PreH38 : ((0 : Int) <= factor_value)) (PreH39 : (factor_value < modulus)) (PreH40 : ((0 : Int) <= (n * (n + 1)))) (PreH41 : ((n * (n + 1)) <= INT_MAX)) (PreH42 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH43 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH44 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH3 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH4 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH5 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH6 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH7 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH8 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH9 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH10 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH11 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH12 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH13 : (inverse_scale_ptr ≠ (0 : Int))) (PreH14 : (inverse_factor_ptr ≠ (0 : Int))) (PreH15 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH16 : ((0 : Int) <= inverse_scale_value)) (PreH17 : (inverse_scale_value < modulus)) (PreH18 : ((0 : Int) <= inverse_factor_value)) (PreH19 : (inverse_factor_value < modulus)) (PreH20 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH21 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH22 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH23 : ((n * (n + 1)) > (0 : Int))) (PreH24 : (retval ≠ (0 : Int))) (PreH25 : (p ≠ (0 : Int))) (PreH26 : (aug ≠ (0 : Int))) (PreH27 : (scale ≠ (0 : Int))) (PreH28 : (factor ≠ (0 : Int))) (PreH29 : (2 <= n)) (PreH30 : (n <= 256)) (PreH31 : ( AUXLib.Prime.prime  modulus)) (PreH32 : ((0 : Int) <= row1)) (PreH33 : (row1 < n)) (PreH34 : ((0 : Int) <= row2)) (PreH35 : (row2 < n)) (PreH36 : (row1 ≠ row2)) (PreH37 : ((0 : Int) < scale_value)) (PreH38 : (scale_value < modulus)) (PreH39 : ((0 : Int) <= factor_value)) (PreH40 : (factor_value < modulus)) (PreH41 : ((0 : Int) <= (n * (n + 1)))) (PreH42 : ((n * (n + 1)) <= INT_MAX)) (PreH43 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH44 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH45 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”
) ∨
(
forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH13 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH16 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH19 : (inverse_scale_ptr ≠ (0 : Int))) (PreH20 : (inverse_factor_ptr ≠ (0 : Int))) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH22 : ((0 : Int) <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : ((0 : Int) <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH27 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH28 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH29 : ((n * (n + 1)) > (0 : Int))) (PreH30 : (retval ≠ (0 : Int))) (PreH31 : (p ≠ (0 : Int))) (PreH32 : (aug ≠ (0 : Int))) (PreH33 : (scale ≠ (0 : Int))) (PreH34 : (factor ≠ (0 : Int))) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : ( AUXLib.Prime.prime  modulus)) (PreH38 : ((0 : Int) <= row1)) (PreH39 : (row1 < n)) (PreH40 : ((0 : Int) <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 ≠ row2)) (PreH43 : ((0 : Int) < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : ((0 : Int) <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : ((0 : Int) <= (n * (n + 1)))) (PreH48 : ((n * (n + 1)) <= INT_MAX)) (PreH49 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH51 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (rep_matrix result_entries_4 n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ” &&
  “ (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”
)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH13 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH16 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH19 : (inverse_scale_ptr ≠ (0 : Int))) (PreH20 : (inverse_factor_ptr ≠ (0 : Int))) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH22 : ((0 : Int) <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : ((0 : Int) <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH27 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH28 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH29 : ((n * (n + 1)) > (0 : Int))) (PreH30 : (retval ≠ (0 : Int))) (PreH31 : (p ≠ (0 : Int))) (PreH32 : (aug ≠ (0 : Int))) (PreH33 : (scale ≠ (0 : Int))) (PreH34 : (factor ≠ (0 : Int))) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : ( AUXLib.Prime.prime  modulus)) (PreH38 : ((0 : Int) <= row1)) (PreH39 : (row1 < n)) (PreH40 : ((0 : Int) <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 ≠ row2)) (PreH43 : ((0 : Int) < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : ((0 : Int) <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : ((0 : Int) <= (n * (n + 1)))) (PreH48 : ((n * (n + 1)) <= INT_MAX)) (PreH49 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH51 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (rep_matrix result_entries_4 n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (row2 <= INT_MAX)) (PreH2 : (row1 <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (row2 >= INT_MIN)) (PreH5 : (row1 >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH13 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH16 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH19 : (inverse_scale_ptr ≠ (0 : Int))) (PreH20 : (inverse_factor_ptr ≠ (0 : Int))) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH22 : ((0 : Int) <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : ((0 : Int) <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH27 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH28 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH29 : ((n * (n + 1)) > (0 : Int))) (PreH30 : (retval ≠ (0 : Int))) (PreH31 : (p ≠ (0 : Int))) (PreH32 : (aug ≠ (0 : Int))) (PreH33 : (scale ≠ (0 : Int))) (PreH34 : (factor ≠ (0 : Int))) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : ( AUXLib.Prime.prime  modulus)) (PreH38 : ((0 : Int) <= row1)) (PreH39 : (row1 < n)) (PreH40 : ((0 : Int) <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 ≠ row2)) (PreH43 : ((0 : Int) < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : ((0 : Int) <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : ((0 : Int) <= (n * (n + 1)))) (PreH48 : ((n * (n + 1)) <= INT_MAX)) (PreH49 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH51 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** ((( &( "inverse_scale" ) )) # Ptr |-> (inverse_scale_ptr))
  ** ((( &( "inverse_factor" ) )) # Ptr |-> (inverse_factor_ptr))
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** ((( &( "work" ) )) # Ptr |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "aug" ) )) # Ptr |-> (aug))
  ** ((( &( "row1" ) )) # Int |-> (row1))
  ** ((( &( "row2" ) )) # Int |-> (row2))
  ** ((( &( "scale" ) )) # Ptr |-> (scale))
  ** ((( &( "factor" ) )) # Ptr |-> (factor))
|--
  “ (mat_mod modulus n (n + 1) (matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) ”

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_8_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) ,
forall (PreH1 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH2 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH3 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH4 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH5 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH6 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH7 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH8 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH9 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH10 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH11 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH12 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH13 : (inverse_scale_ptr ≠ (0 : Int))) (PreH14 : (inverse_factor_ptr ≠ (0 : Int))) (PreH15 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH16 : ((0 : Int) <= inverse_scale_value)) (PreH17 : (inverse_scale_value < modulus)) (PreH18 : ((0 : Int) <= inverse_factor_value)) (PreH19 : (inverse_factor_value < modulus)) (PreH20 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH21 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH22 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH23 : ((n * (n + 1)) > (0 : Int))) (PreH24 : (retval ≠ (0 : Int))) (PreH25 : (p ≠ (0 : Int))) (PreH26 : (aug ≠ (0 : Int))) (PreH27 : (scale ≠ (0 : Int))) (PreH28 : (factor ≠ (0 : Int))) (PreH29 : (2 <= n)) (PreH30 : (n <= 256)) (PreH31 : ( AUXLib.Prime.prime  modulus)) (PreH32 : ((0 : Int) <= row1)) (PreH33 : (row1 < n)) (PreH34 : ((0 : Int) <= row2)) (PreH35 : (row2 < n)) (PreH36 : (row1 ≠ row2)) (PreH37 : ((0 : Int) < scale_value)) (PreH38 : (scale_value < modulus)) (PreH39 : ((0 : Int) <= factor_value)) (PreH40 : (factor_value < modulus)) (PreH41 : ((0 : Int) <= (n * (n + 1)))) (PreH42 : ((n * (n + 1)) <= INT_MAX)) (PreH43 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH44 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH45 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ (modulus > (0 : Int)) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) after_inverse_elimination_matrix) ” &&
  “ (mat_mod modulus n (n + 1) after_inverse_elimination_matrix) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_4)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure (programVariables := programVariables) -> test_row_roundtrip_mod_gmp_partial_solve_wit_8_aux (programVariables := programVariables)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) ,
forall (PreH1 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH2 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH3 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH4 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH5 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH6 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH7 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH8 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH9 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH11 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH12 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH14 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH15 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH16 : (inverse_scale_ptr ≠ (0 : Int))) (PreH17 : (inverse_factor_ptr ≠ (0 : Int))) (PreH18 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH19 : ((0 : Int) <= inverse_scale_value)) (PreH20 : (inverse_scale_value < modulus)) (PreH21 : ((0 : Int) <= inverse_factor_value)) (PreH22 : (inverse_factor_value < modulus)) (PreH23 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH24 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH25 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH26 : ((n * (n + 1)) > (0 : Int))) (PreH27 : (retval ≠ (0 : Int))) (PreH28 : (p ≠ (0 : Int))) (PreH29 : (aug ≠ (0 : Int))) (PreH30 : (scale ≠ (0 : Int))) (PreH31 : (factor ≠ (0 : Int))) (PreH32 : (2 <= n)) (PreH33 : (n <= 256)) (PreH34 : ( AUXLib.Prime.prime  modulus)) (PreH35 : ((0 : Int) <= row1)) (PreH36 : (row1 < n)) (PreH37 : ((0 : Int) <= row2)) (PreH38 : (row2 < n)) (PreH39 : (row1 ≠ row2)) (PreH40 : ((0 : Int) < scale_value)) (PreH41 : (scale_value < modulus)) (PreH42 : ((0 : Int) <= factor_value)) (PreH43 : (factor_value < modulus)) (PreH44 : ((0 : Int) <= (n * (n + 1)))) (PreH45 : ((n * (n + 1)) <= INT_MAX)) (PreH46 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH47 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH48 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_5)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_5)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) ,
forall (PreH1 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH2 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH3 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH4 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH5 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH6 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH7 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH8 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH9 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH10 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH11 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH12 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH13 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH14 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH15 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH16 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH17 : (inverse_scale_ptr ≠ (0 : Int))) (PreH18 : (inverse_factor_ptr ≠ (0 : Int))) (PreH19 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH20 : ((0 : Int) <= inverse_scale_value)) (PreH21 : (inverse_scale_value < modulus)) (PreH22 : ((0 : Int) <= inverse_factor_value)) (PreH23 : (inverse_factor_value < modulus)) (PreH24 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH25 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH26 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH27 : ((n * (n + 1)) > (0 : Int))) (PreH28 : (retval ≠ (0 : Int))) (PreH29 : (p ≠ (0 : Int))) (PreH30 : (aug ≠ (0 : Int))) (PreH31 : (scale ≠ (0 : Int))) (PreH32 : (factor ≠ (0 : Int))) (PreH33 : (2 <= n)) (PreH34 : (n <= 256)) (PreH35 : ( AUXLib.Prime.prime  modulus)) (PreH36 : ((0 : Int) <= row1)) (PreH37 : (row1 < n)) (PreH38 : ((0 : Int) <= row2)) (PreH39 : (row2 < n)) (PreH40 : (row1 ≠ row2)) (PreH41 : ((0 : Int) < scale_value)) (PreH42 : (scale_value < modulus)) (PreH43 : ((0 : Int) <= factor_value)) (PreH44 : (factor_value < modulus)) (PreH45 : ((0 : Int) <= (n * (n + 1)))) (PreH46 : ((n * (n + 1)) <= INT_MAX)) (PreH47 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH48 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH49 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array retval (n * (n + 1)) result_entries_5)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 256) ” &&
  “ ((0 : Int) <= (n * (n + 1))) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ ((0 : Int) <= row1) ” &&
  “ (row1 < n) ” &&
  “ ((0 : Int) <= row2) ” &&
  “ (row2 < n) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) (matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (mpz_array retval (n * (n + 1)) result_entries_5)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) ,
forall (PreH1 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH2 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH3 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH4 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH6 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH7 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH8 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH10 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH11 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH12 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH13 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH14 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH15 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH16 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH17 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH18 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH19 : (inverse_scale_ptr ≠ (0 : Int))) (PreH20 : (inverse_factor_ptr ≠ (0 : Int))) (PreH21 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH22 : ((0 : Int) <= inverse_scale_value)) (PreH23 : (inverse_scale_value < modulus)) (PreH24 : ((0 : Int) <= inverse_factor_value)) (PreH25 : (inverse_factor_value < modulus)) (PreH26 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH27 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH28 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH29 : ((n * (n + 1)) > (0 : Int))) (PreH30 : (retval ≠ (0 : Int))) (PreH31 : (p ≠ (0 : Int))) (PreH32 : (aug ≠ (0 : Int))) (PreH33 : (scale ≠ (0 : Int))) (PreH34 : (factor ≠ (0 : Int))) (PreH35 : (2 <= n)) (PreH36 : (n <= 256)) (PreH37 : ( AUXLib.Prime.prime  modulus)) (PreH38 : ((0 : Int) <= row1)) (PreH39 : (row1 < n)) (PreH40 : ((0 : Int) <= row2)) (PreH41 : (row2 < n)) (PreH42 : (row1 ≠ row2)) (PreH43 : ((0 : Int) < scale_value)) (PreH44 : (scale_value < modulus)) (PreH45 : ((0 : Int) <= factor_value)) (PreH46 : (factor_value < modulus)) (PreH47 : ((0 : Int) <= (n * (n + 1)))) (PreH48 : ((n * (n + 1)) <= INT_MAX)) (PreH49 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH50 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH51 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  ** (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) ,
forall (PreH1 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH2 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH3 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH4 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH5 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH6 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH7 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH8 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH9 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH10 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH11 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH12 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH13 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH14 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH15 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH16 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH17 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH18 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH19 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH20 : (inverse_scale_ptr ≠ (0 : Int))) (PreH21 : (inverse_factor_ptr ≠ (0 : Int))) (PreH22 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH23 : ((0 : Int) <= inverse_scale_value)) (PreH24 : (inverse_scale_value < modulus)) (PreH25 : ((0 : Int) <= inverse_factor_value)) (PreH26 : (inverse_factor_value < modulus)) (PreH27 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH28 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH29 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH30 : ((n * (n + 1)) > (0 : Int))) (PreH31 : (retval ≠ (0 : Int))) (PreH32 : (p ≠ (0 : Int))) (PreH33 : (aug ≠ (0 : Int))) (PreH34 : (scale ≠ (0 : Int))) (PreH35 : (factor ≠ (0 : Int))) (PreH36 : (2 <= n)) (PreH37 : (n <= 256)) (PreH38 : ( AUXLib.Prime.prime  modulus)) (PreH39 : ((0 : Int) <= row1)) (PreH40 : (row1 < n)) (PreH41 : ((0 : Int) <= row2)) (PreH42 : (row2 < n)) (PreH43 : (row1 ≠ row2)) (PreH44 : ((0 : Int) < scale_value)) (PreH45 : (scale_value < modulus)) (PreH46 : ((0 : Int) <= factor_value)) (PreH47 : (factor_value < modulus)) (PreH48 : ((0 : Int) <= (n * (n + 1)))) (PreH49 : ((n * (n + 1)) <= INT_MAX)) (PreH50 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH51 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH52 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (store_Z p modulus)
  ** (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (retval ≠ (0 : Int))) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (aug ≠ (0 : Int))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= INT_MAX) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((n * (n + 1)) <= INT_MAX) ” &&
  “ (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((n * (n + 1)) > (0 : Int)) -> (retval ≠ (0 : Int))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1) ” &&
  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix)) ” &&
  “ ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (mpz_array retval (n * (n + 1)) result_entries_6)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z inverse_factor_ptr inverse_factor_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1) ” &&
  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix)) ” &&
  “ ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (store_Z inverse_factor_ptr inverse_factor_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1) ” &&
  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix)) ” &&
  “ ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((inverse_factor_ptr) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z inverse_scale_ptr inverse_scale_value)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1) ” &&
  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix)) ” &&
  “ ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  (store_Z inverse_scale_ptr inverse_scale_value)
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (original_entries : (List Int)) (modulus : Int) (scale_value : Int) (factor_value : Int) (n : Int) (p : Int) (aug : Int) (row1 : Int) (row2 : Int) (scale : Int) (factor : Int) (inverse_scale_value : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) (restored_matrix : matrix) (retval : Int) (inverse_scale_ptr : Int) (inverse_factor_ptr : Int) (result_entries : (List Int)) (result_entries_2 : (List Int)) (result_entries_3 : (List Int)) (eliminated_matrix_2 : matrix) (result_entries_4 : (List Int)) (scaled_matrix_2 : matrix) (result_entries_5 : (List Int)) (swapped_matrix_2 : matrix) (result_entries_6 : (List Int)) (retval_2 : Int) (size : Int) (capacity : Int) (limbs_ptr : Int) ,
forall (PreH1 : ((0 : Int) <= retval_2)) (PreH2 : (retval_2 <= 1)) (PreH3 : ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix))) (PreH4 : ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix)))) (PreH5 : (rep_matrix result_entries_6 n (n + 1) restored_matrix)) (PreH6 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH7 : (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2)))) (PreH8 : (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2)))) (PreH9 : (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2)) (PreH10 : (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH11 : (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value)))) (PreH12 : (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2)) (PreH13 : (mat_mod modulus n (n + 1) scaled_matrix_2)) (PreH14 : (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH15 : (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value)))) (PreH16 : (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2)) (PreH17 : (mat_mod modulus n (n + 1) eliminated_matrix_2)) (PreH18 : (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value)))) (PreH19 : (rep_matrix result_entries_3 n (n + 1) eliminated_matrix)) (PreH20 : (mat_mod modulus n (n + 1) eliminated_matrix)) (PreH21 : (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value)))) (PreH22 : (rep_matrix result_entries_2 n (n + 1) scaled_matrix)) (PreH23 : (mat_mod modulus n (n + 1) scaled_matrix)) (PreH24 : (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2)))) (PreH25 : (rep_matrix result_entries n (n + 1) swapped_matrix)) (PreH26 : (inverse_scale_ptr ≠ (0 : Int))) (PreH27 : (inverse_factor_ptr ≠ (0 : Int))) (PreH28 : (mod_inverse_spec modulus scale_value inverse_scale_value)) (PreH29 : ((0 : Int) <= inverse_scale_value)) (PreH30 : (inverse_scale_value < modulus)) (PreH31 : ((0 : Int) <= inverse_factor_value)) (PreH32 : (inverse_factor_value < modulus)) (PreH33 : ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int))) (PreH34 : ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int)))) (PreH35 : ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value)))) (PreH36 : ((n * (n + 1)) > (0 : Int))) (PreH37 : (retval ≠ (0 : Int))) (PreH38 : (p ≠ (0 : Int))) (PreH39 : (aug ≠ (0 : Int))) (PreH40 : (scale ≠ (0 : Int))) (PreH41 : (factor ≠ (0 : Int))) (PreH42 : (2 <= n)) (PreH43 : (n <= 256)) (PreH44 : ( AUXLib.Prime.prime  modulus)) (PreH45 : ((0 : Int) <= row1)) (PreH46 : (row1 < n)) (PreH47 : ((0 : Int) <= row2)) (PreH48 : (row2 < n)) (PreH49 : (row1 ≠ row2)) (PreH50 : ((0 : Int) < scale_value)) (PreH51 : (scale_value < modulus)) (PreH52 : ((0 : Int) <= factor_value)) (PreH53 : (factor_value < modulus)) (PreH54 : ((0 : Int) <= (n * (n + 1)))) (PreH55 : ((n * (n + 1)) <= INT_MAX)) (PreH56 : (((n * (n + 1)) * mpz_sizeof) <= UINT_MAX)) (PreH57 : (rep_matrix original_entries n (n + 1) original_matrix)) (PreH58 : (mat_mod modulus n (n + 1) original_matrix)) ,
  ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)
|--
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 1) ” &&
  “ ((retval_2 = 1) -> (matrix_eq_on n (n + 1) restored_matrix original_matrix)) ” &&
  “ ((retval_2 = (0 : Int)) -> ¬((matrix_eq_on n (n + 1) restored_matrix original_matrix))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) restored_matrix) ” &&
  “ (rep_matrix original_entries n (n + 1) original_matrix) ” &&
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ” &&
  “ (swapped_matrix_2 = (matrix_row_swap ((matrix_row_scale_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_elim_mod (modulus) ((matrix_row_scale_mod (modulus) ((matrix_row_swap (original_matrix) (row1) (row2))) (row1) (scale_value))) (row1) (row2) (factor_value))) (row1) (row2) (inverse_factor_value))) (row1) (inverse_scale_value))) (row1) (row2))) ” &&
  “ (rep_matrix result_entries_6 n (n + 1) swapped_matrix_2) ” &&
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (scaled_matrix_2 = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ” &&
  “ (rep_matrix result_entries_5 n (n + 1) scaled_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix_2) ” &&
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (eliminated_matrix_2 = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ” &&
  “ (rep_matrix result_entries_4 n (n + 1) eliminated_matrix_2) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix_2) ” &&
  “ (eliminated_matrix = (matrix_row_elim_mod (modulus) (scaled_matrix) (row1) (row2) (factor_value))) ” &&
  “ (rep_matrix result_entries_3 n (n + 1) eliminated_matrix) ” &&
  “ (mat_mod modulus n (n + 1) eliminated_matrix) ” &&
  “ (scaled_matrix = (matrix_row_scale_mod (modulus) (swapped_matrix) (row1) (scale_value))) ” &&
  “ (rep_matrix result_entries_2 n (n + 1) scaled_matrix) ” &&
  “ (mat_mod modulus n (n + 1) scaled_matrix) ” &&
  “ (swapped_matrix = (matrix_row_swap (original_matrix) (row1) (row2))) ” &&
  “ (rep_matrix result_entries n (n + 1) swapped_matrix) ” &&
  “ (inverse_scale_ptr ≠ (0 : Int)) ” &&
  “ (inverse_factor_ptr ≠ (0 : Int)) ” &&
  “ (mod_inverse_spec modulus scale_value inverse_scale_value) ” &&
  “ ((0 : Int) <= inverse_scale_value) ” &&
  “ (inverse_scale_value < modulus) ” &&
  “ ((0 : Int) <= inverse_factor_value) ” &&
  “ (inverse_factor_value < modulus) ” &&
  “ ((Z.rem (factor_value + inverse_factor_value) modulus) = (0 : Int)) ” &&
  “ ((factor_value = (0 : Int)) -> (inverse_factor_value = (0 : Int))) ” &&
  “ ((factor_value ≠ (0 : Int)) -> (inverse_factor_value = (modulus - factor_value))) ” &&
  “ ((n * (n + 1)) > (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (p ≠ (0 : Int)) ” &&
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
  &&  ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (capacity))
  ** ((&(((inverse_scale_ptr) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (limbs_ptr))
  ** (mpz_array aug (n * (n + 1)) original_entries)
  ** (store_Z p modulus)
  ** (store_Z factor factor_value)
  ** (store_Z scale scale_value)

noncomputable def test_row_roundtrip_mod_gmp_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (modulus : Int) (row1 : Int) (row2 : Int) (inverse_factor_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) ,
  TT && emp 
|--
  EX after_inverse_elimination_matrix : matrix,
  “ (after_inverse_elimination_matrix = (matrix_row_elim_mod (modulus) (eliminated_matrix) (row1) (row2) (inverse_factor_value))) ”
  &&  emp

noncomputable def test_row_roundtrip_mod_gmp_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (modulus : Int) (row1 : Int) (inverse_scale_value : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) ,
  TT && emp 
|--
  EX after_inverse_scale_matrix : matrix,
  “ (after_inverse_scale_matrix = (matrix_row_scale_mod (modulus) (after_inverse_elimination_matrix) (row1) (inverse_scale_value))) ”
  &&  emp

noncomputable def test_row_roundtrip_mod_gmp_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (original_matrix : matrix) (row1 : Int) (row2 : Int) (swapped_matrix : matrix) (scaled_matrix : matrix) (eliminated_matrix : matrix) (after_inverse_elimination_matrix : matrix) (after_inverse_scale_matrix : matrix) ,
  TT && emp 
|--
  EX restored_matrix : matrix,
  “ (restored_matrix = (matrix_row_swap (after_inverse_scale_matrix) (row1) (row2))) ”
  &&  emp


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_1 : test_row_roundtrip_mod_gmp_safety_wit_1 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_2 : test_row_roundtrip_mod_gmp_safety_wit_2 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_3 : test_row_roundtrip_mod_gmp_safety_wit_3 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_4 : test_row_roundtrip_mod_gmp_safety_wit_4 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_5 : test_row_roundtrip_mod_gmp_safety_wit_5 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_6 : test_row_roundtrip_mod_gmp_safety_wit_6 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_safety_wit_7 : test_row_roundtrip_mod_gmp_safety_wit_7 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_1 : test_row_roundtrip_mod_gmp_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2 : test_row_roundtrip_mod_gmp_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_3 : test_row_roundtrip_mod_gmp_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4 : test_row_roundtrip_mod_gmp_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_5 : test_row_roundtrip_mod_gmp_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_6 : test_row_roundtrip_mod_gmp_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_7 : test_row_roundtrip_mod_gmp_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8 : test_row_roundtrip_mod_gmp_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_9 : test_row_roundtrip_mod_gmp_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_10 : test_row_roundtrip_mod_gmp_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_11 : test_row_roundtrip_mod_gmp_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_12 : test_row_roundtrip_mod_gmp_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_13 : test_row_roundtrip_mod_gmp_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_14 : test_row_roundtrip_mod_gmp_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_15 : test_row_roundtrip_mod_gmp_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_16 : test_row_roundtrip_mod_gmp_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_17 : test_row_roundtrip_mod_gmp_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_1 : test_row_roundtrip_mod_gmp_which_implies_wit_1 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_2 : test_row_roundtrip_mod_gmp_which_implies_wit_2 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_which_implies_wit_3 : test_row_roundtrip_mod_gmp_which_implies_wit_3 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_return_wit_1 : test_row_roundtrip_mod_gmp_return_wit_1 (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure (programVariables := programVariables)

end SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_goal
