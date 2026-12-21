import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program
import SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program_spec
import SimpleC.EE.test_code_verify.gmp_def_h_program
import SimpleC.EE.test_code_verify.gmp_array_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.copy_matrix_gmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program
open SimpleC.EE.test_code_verify.gmp_def_h_program
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance copy_matrix_gmp_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def copy_matrix_gmp_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((rows * cols) = (0 : Int))) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rows * cols)) ”

noncomputable def copy_matrix_gmp_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH10 : (source ≠ (0 : Int))) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rows * cols)) ”

noncomputable def copy_matrix_gmp_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH10 : ((rows * cols) = (0 : Int))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_matrix_gmp_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (rows = r)) (PreH2 : (cols = c)) (PreH3 : (source = s)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH10 : (source ≠ (0 : Int))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_matrix_gmp_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((rows * cols) = (0 : Int))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ False ”

noncomputable def copy_matrix_gmp_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((rows * cols) = (0 : Int))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_matrix_gmp_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_matrix_gmp_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : ((0 : Int) <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : ((0 : Int) <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols) <= INT_MAX)) (PreH11 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : (source ≠ (0 : Int))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** ((( &( "destination" ) )) # Ptr |-> (retval))
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copy_matrix_gmp_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_Z (destination + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** ((( &( "destination" ) )) # Ptr |-> (destination))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (mpz_raw_range destination (i + 1) count)
  ** ((( &( "rows" ) )) # Int |-> (r))
  ** ((( &( "cols" ) )) # Int |-> (c))
  ** ((( &( "source" ) )) # Ptr |-> (s))
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def copy_matrix_gmp_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_Z (destination + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** ((( &( "destination" ) )) # Ptr |-> (destination))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (mpz_raw_range destination (i + 1) count)
  ** ((( &( "rows" ) )) # Int |-> (r))
  ** ((( &( "cols" ) )) # Int |-> (c))
  ** ((( &( "source" ) )) # Ptr |-> (s))
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def copy_matrix_gmp_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : ((0 : Int) <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : ((0 : Int) <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols) <= INT_MAX)) (PreH11 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : (source ≠ (0 : Int))) ,
  (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((rows * cols) = (r * c)) ” &&
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (s ≠ (0 : Int)) ”
  &&  ((( &( "rows" ) )) # Int |-> (r))
  ** ((( &( "cols" ) )) # Int |-> (c))
  ** ((( &( "source" ) )) # Ptr |-> (s))
  ** (mpz_array s (rows * cols) l)
  ** (store_array_rec mpz_store retval (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))
  ** (mpz_raw_range retval (0 : Int) (rows * cols))
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : ((0 : Int) <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : ((0 : Int) <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols) <= INT_MAX)) (PreH11 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : (source ≠ (0 : Int))) ,
  (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** (mpz_array source (rows * cols) l)
|--
  (mpz_array s (rows * cols) l)
  ** (store_array_rec mpz_store retval (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))
  ** (mpz_raw_range retval (0 : Int) (rows * cols))
)

noncomputable def copy_matrix_gmp_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = r)) (PreH4 : (cols = c)) (PreH5 : (source = s)) (PreH6 : ((0 : Int) <= rows)) (PreH7 : (rows <= INT_MAX)) (PreH8 : ((0 : Int) <= cols)) (PreH9 : (cols <= INT_MAX)) (PreH10 : ((rows * cols) <= INT_MAX)) (PreH11 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH12 : (source ≠ (0 : Int))) ,
  (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** (mpz_array source (rows * cols) l)
|--
  (mpz_array s (rows * cols) l)
  ** (store_array_rec mpz_store retval (0 : Int) (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))
  ** (mpz_raw_range retval (0 : Int) (rows * cols))

noncomputable def copy_matrix_gmp_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_Z (destination + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** (mpz_raw_range destination (i + 1) count)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  “ (count = (r * c)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (destination ≠ (0 : Int)) ” &&
  “ (s ≠ (0 : Int)) ”
  &&  (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (l)))
  ** (mpz_raw_range destination (i + 1) count)
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (store_Z (destination + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** (mpz_raw_range destination (i + 1) count)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  (store_array_rec mpz_store destination (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (l)))
  ** (mpz_raw_range destination (i + 1) count)
)

noncomputable def copy_matrix_gmp_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (store_Z (destination + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** (mpz_raw_range destination (i + 1) count)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  (store_array_rec mpz_store destination (0 : Int) (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (l)))
  ** (mpz_raw_range destination (i + 1) count)

noncomputable def copy_matrix_gmp_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (mpz_raw_range destination i count)
|--
  “ ((r * c) > (0 : Int)) ” &&
  “ (destination ≠ (0 : Int)) ”
  &&  (mpz_array s (r * c) l)
  ** (mpz_array destination (r * c) l)
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (mpz_raw_range destination i count)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array destination (r * c) l)
)

noncomputable def copy_matrix_gmp_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (mpz_raw_range destination i count)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array destination (r * c) l)

noncomputable def copy_matrix_gmp_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((rows * cols) = (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  “ ((r * c) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((rows * cols) = (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)
)

noncomputable def copy_matrix_gmp_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : ((rows * cols) = (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)

noncomputable def copy_matrix_gmp_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  “ ((r * c) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ”
  &&  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)
)

noncomputable def copy_matrix_gmp_return_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  (mpz_array s (r * c) l)
  ** (mpz_array (0 : Int) (r * c) l)

noncomputable def copy_matrix_gmp_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  ((( &( "destination" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((Z.rem (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ” &&
  “ ((unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32))) ”
) ∨
(
forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : ((0 : Int) <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : ((0 : Int) <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols) <= INT_MAX)) (PreH13 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : (source ≠ (0 : Int))) ,
  ((( &( "destination" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) < (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32))) ” &&
  “ ((unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((Z.rem (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ”
)

noncomputable def copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : ((0 : Int) <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : ((0 : Int) <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols) <= INT_MAX)) (PreH13 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : (source ≠ (0 : Int))) ,
  ((( &( "destination" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) < (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32))) ”

noncomputable def copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : ((0 : Int) <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : ((0 : Int) <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols) <= INT_MAX)) (PreH13 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : (source ≠ (0 : Int))) ,
  ((( &( "destination" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ”

noncomputable def copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = r)) (PreH6 : (cols = c)) (PreH7 : (source = s)) (PreH8 : ((0 : Int) <= rows)) (PreH9 : (rows <= INT_MAX)) (PreH10 : ((0 : Int) <= cols)) (PreH11 : (cols <= INT_MAX)) (PreH12 : ((rows * cols) <= INT_MAX)) (PreH13 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH14 : (source ≠ (0 : Int))) ,
  ((( &( "destination" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "source" ) )) # Ptr |-> (source))
  ** (mpz_array source (rows * cols) l)
|--
  “ ((Z.rem (unsigned_last_nbits (((r * c) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ”

noncomputable def copy_matrix_gmp_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (rows : Int) (cols : Int) (source : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : (rows = r)) (PreH3 : (cols = c)) (PreH4 : (source = s)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH11 : (source ≠ (0 : Int))) ,
  (mpz_array source (rows * cols) l)
|--
  “ ((0 : Int) < (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32))) ” &&
  “ ((unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((Z.rem (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ” &&
  “ ((rows * cols) ≠ (0 : Int)) ” &&
  “ (rows = r) ” &&
  “ (cols = c) ” &&
  “ (source = s) ” &&
  “ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (source ≠ (0 : Int)) ”
  &&  (mpz_array source (rows * cols) l)

noncomputable def copy_matrix_gmp_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  copy_matrix_gmp_partial_solve_wit_1_pure (programVariables := programVariables) -> copy_matrix_gmp_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def copy_matrix_gmp_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
  ** (mpz_raw_range destination i count)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ (i < count) ” &&
  “ (count = (r * c)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ” &&
  “ (destination ≠ (0 : Int)) ” &&
  “ (s ≠ (0 : Int)) ”
  &&  (mpz_raw_range destination i count)
  ** (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))

noncomputable def copy_matrix_gmp_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (r : Int) (c : Int) (s : Int) (count : Int) (i : Int) (destination : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (r * c))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) (PreH7 : (destination ≠ (0 : Int))) (PreH8 : (s ≠ (0 : Int))) ,
  ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (mpz_raw_range destination (i + 1) count)
  ** (mpz_array s count l)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))
|--
  “ (i < count) ” &&
  “ (count = (r * c)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ” &&
  “ (destination ≠ (0 : Int)) ” &&
  “ (s ≠ (0 : Int)) ”
  &&  ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (store_Z (s + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) (i) (l) ((0 : Int))))
  ** (mpz_missing_i s i (0 : Int) count l)
  ** (mpz_raw_range destination (i + 1) count)
  ** (store_array_rec mpz_store destination (0 : Int) i ((@sublist Int) ((0 : Int)) (i) (l)))

noncomputable def copy_matrix_gmp_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.test_code_verify.copy_matrix_gmp_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (i : Int) (count : Int) (destination : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (mpz_raw_range destination i count)
|--
  ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |->_)
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |->_)
  ** (mpz_raw_range destination (i + 1) count)
) ∨
(
forall (i : Int) (count : Int) (destination : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (mpz_raw_range destination i count)
|--
  EX x : Int, EX x_2 : Int, EX x_3 : Int,
  ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_d")) # Ptr |-> (x_3))
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_size")) # Int |-> (x_2))
  ** ((&((((destination + (i * sizeof(struct "__mpz_struct")))) # struct "__mpz_struct") ->ₛ "_mp_alloc")) # Int |-> (x))
  ** (mpz_raw_range destination (i + 1) count)
)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_copy_matrix_gmp_safety_wit_1 : copy_matrix_gmp_safety_wit_1 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_2 : copy_matrix_gmp_safety_wit_2 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_3 : copy_matrix_gmp_safety_wit_3 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_4 : copy_matrix_gmp_safety_wit_4 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_5 : copy_matrix_gmp_safety_wit_5 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_6 : copy_matrix_gmp_safety_wit_6 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_7 : copy_matrix_gmp_safety_wit_7 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_8 : copy_matrix_gmp_safety_wit_8 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_9 : copy_matrix_gmp_safety_wit_9 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_safety_wit_10 : copy_matrix_gmp_safety_wit_10 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_partial_solve_wit_1 : copy_matrix_gmp_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_partial_solve_wit_2 : copy_matrix_gmp_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_partial_solve_wit_3 : copy_matrix_gmp_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_entail_wit_1 : copy_matrix_gmp_entail_wit_1 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_entail_wit_2 : copy_matrix_gmp_entail_wit_2 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_return_wit_1 : copy_matrix_gmp_return_wit_1 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_return_wit_2 : copy_matrix_gmp_return_wit_2 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_return_wit_3 : copy_matrix_gmp_return_wit_3 (programVariables := programVariables)
  proof_of_copy_matrix_gmp_partial_solve_wit_1_pure : copy_matrix_gmp_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_copy_matrix_gmp_which_implies_wit_1 : copy_matrix_gmp_which_implies_wit_1 (programVariables := programVariables)

end SimpleC.EE.test_code_verify.copy_matrix_gmp_goal
