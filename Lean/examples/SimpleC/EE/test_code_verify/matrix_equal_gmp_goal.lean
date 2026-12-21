import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program
import SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_array_model
import SimpleC.EE.test_code_verify.gmp_matrix_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.matrix_equal_gmp_goal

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

local instance matrix_equal_gmp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def matrix_equal_gmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
|--
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rows * cols)) ”

noncomputable def matrix_equal_gmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH2 : (retval > (0 : Int))) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH10 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH11 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix)) (PreH13 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH2 : (retval = (0 : Int))) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH10 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH11 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix)) (PreH13 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH2 : (retval < (0 : Int))) (PreH3 : (i < count)) (PreH4 : (count = (rows * cols))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (count <= INT_MAX)) (PreH8 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH9 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH10 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH11 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH12 : (rep_matrix left_entries rows cols left_matrix)) (PreH13 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ False ”

noncomputable def matrix_equal_gmp_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ False ”

noncomputable def matrix_equal_gmp_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ False ”

noncomputable def matrix_equal_gmp_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrix_equal_gmp_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def matrix_equal_gmp_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrix_equal_gmp_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "left" ) )) # Ptr |-> (left))
  ** ((( &( "right" ) )) # Ptr |-> (right))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrix_equal_gmp_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
|--
  “ ((rows * cols) = (rows * cols)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries))) ”
  &&  emp
)

noncomputable def matrix_equal_gmp_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : (((rows * cols) > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (rep_matrix left_entries rows cols left_matrix)) (PreH10 : (rep_matrix right_entries rows cols right_matrix)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (right_entries)))

noncomputable def matrix_equal_gmp_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (count = (rows * cols)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((count > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ ((count > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries))) ”
  &&  emp
)

noncomputable def matrix_equal_gmp_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) = ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval = (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (((@sublist Int) ((0 : Int)) ((i + 1)) (left_entries)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (right_entries)))

noncomputable def matrix_equal_gmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (1 = 1) ” &&
  “ (matrix_eq_on rows cols left_matrix right_matrix) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (matrix_eq_on rows cols left_matrix right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

noncomputable def matrix_equal_gmp_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (matrix_eq_on rows cols left_matrix right_matrix) ”

noncomputable def matrix_equal_gmp_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)

noncomputable def matrix_equal_gmp_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

noncomputable def matrix_equal_gmp_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”

noncomputable def matrix_equal_gmp_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) < ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval < (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)

noncomputable def matrix_equal_gmp_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
) ∨
(
forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”
  &&  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)
)

noncomputable def matrix_equal_gmp_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ ¬((matrix_eq_on rows cols left_matrix right_matrix)) ”

noncomputable def matrix_equal_gmp_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Znth Int) (i) (left_entries) ((0 : Int))) > ((@Znth Int) (i) (right_entries) ((0 : Int))))) (PreH3 : (retval > (0 : Int))) (PreH4 : (i < count)) (PreH5 : (count = (rows * cols))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= count)) (PreH8 : (count <= INT_MAX)) (PreH9 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH11 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH12 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH13 : (rep_matrix left_entries rows cols left_matrix)) (PreH14 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  (mpz_array left (rows * cols) left_entries)
  ** (mpz_array right (rows * cols) right_entries)

noncomputable def matrix_equal_gmp_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.matrix_equal_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left_entries : (List Int)) (right_entries : (List Int)) (left_matrix : matrix) (right_matrix : matrix) (rows : Int) (cols : Int) (left : Int) (right : Int) (count : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (rows * cols))) (PreH3 : ((0 : Int) <= i)) (PreH4 : (i <= count)) (PreH5 : (count <= INT_MAX)) (PreH6 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH7 : ((count > (0 : Int)) -> (left ≠ (0 : Int)))) (PreH8 : ((count > (0 : Int)) -> (right ≠ (0 : Int)))) (PreH9 : (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries)))) (PreH10 : (rep_matrix left_entries rows cols left_matrix)) (PreH11 : (rep_matrix right_entries rows cols right_matrix)) ,
  (mpz_array left count left_entries)
  ** (mpz_array right count right_entries)
|--
  “ (i < count) ” &&
  “ (count = (rows * cols)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ ((count > (0 : Int)) -> (left ≠ (0 : Int))) ” &&
  “ ((count > (0 : Int)) -> (right ≠ (0 : Int))) ” &&
  “ (((@sublist Int) ((0 : Int)) (i) (left_entries)) = ((@sublist Int) ((0 : Int)) (i) (right_entries))) ” &&
  “ (rep_matrix left_entries rows cols left_matrix) ” &&
  “ (rep_matrix right_entries rows cols right_matrix) ”
  &&  (store_Z (left + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (left_entries) ((0 : Int))))
  ** (store_Z (right + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (right_entries) ((0 : Int))))
  ** (mpz_missing_i right i (0 : Int) count right_entries)
  ** (mpz_missing_i left i (0 : Int) count left_entries)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_matrix_equal_gmp_safety_wit_1 : matrix_equal_gmp_safety_wit_1 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_2 : matrix_equal_gmp_safety_wit_2 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_3 : matrix_equal_gmp_safety_wit_3 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_4 : matrix_equal_gmp_safety_wit_4 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_5 : matrix_equal_gmp_safety_wit_5 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_6 : matrix_equal_gmp_safety_wit_6 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_7 : matrix_equal_gmp_safety_wit_7 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_8 : matrix_equal_gmp_safety_wit_8 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_9 : matrix_equal_gmp_safety_wit_9 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_10 : matrix_equal_gmp_safety_wit_10 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_11 : matrix_equal_gmp_safety_wit_11 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_12 : matrix_equal_gmp_safety_wit_12 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_safety_wit_13 : matrix_equal_gmp_safety_wit_13 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_partial_solve_wit_1 : matrix_equal_gmp_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_entail_wit_1 : matrix_equal_gmp_entail_wit_1 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_entail_wit_2 : matrix_equal_gmp_entail_wit_2 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_return_wit_1 : matrix_equal_gmp_return_wit_1 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_return_wit_2 : matrix_equal_gmp_return_wit_2 (programVariables := programVariables)
  proof_of_matrix_equal_gmp_return_wit_3 : matrix_equal_gmp_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.test_code_verify.matrix_equal_gmp_goal
