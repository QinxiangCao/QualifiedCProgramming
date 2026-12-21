import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program
import SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance lcs_n_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def longest_common_sequence_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (((@Zlength Int) (ys)) = n)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "stride" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "table" ) ) 1002001)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def longest_common_sequence_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (((@Zlength Int) (ys)) = n)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "stride" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "table" ) ) 1002001)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (((@Zlength Int) (ys)) = n)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "stride" ) )) # Int |-> ((n + 1)))
  ** (intArray.undef_full ( &( "table" ) ) 1002001)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longest_common_sequence_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * i)) ”

noncomputable def longest_common_sequence_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longest_common_sequence_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) ((stride * i)) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longest_common_sequence_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) ((stride * i)) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def longest_common_sequence_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def longest_common_sequence_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def longest_common_sequence_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def longest_common_sequence_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * i) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * i) + j)) ”

noncomputable def longest_common_sequence_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * i)) ”

noncomputable def longest_common_sequence_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1)) ”

noncomputable def longest_common_sequence_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * (i - 1)) + (j - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * (i - 1)) + (j - 1))) ”

noncomputable def longest_common_sequence_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def longest_common_sequence_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * (i - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * (i - 1))) ”

noncomputable def longest_common_sequence_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def longest_common_sequence_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * (i - 1)) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * (i - 1)) + j)) ”

noncomputable def longest_common_sequence_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * (i - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * (i - 1))) ”

noncomputable def longest_common_sequence_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def longest_common_sequence_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * i) + (j - 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * i) + (j - 1))) ”

noncomputable def longest_common_sequence_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def longest_common_sequence_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * i)) ”

noncomputable def longest_common_sequence_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * i) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * i) + j)) ”

noncomputable def longest_common_sequence_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * i)) ”

noncomputable def longest_common_sequence_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * i) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * i) + j)) ”

noncomputable def longest_common_sequence_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * i)) ”

noncomputable def longest_common_sequence_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1))) (PreH11 : ((j + 1) <= (n + 1))) (PreH12 : ((0 : Int) <= ((stride * i) + (j + 1)))) (PreH13 : (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1)))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1))) (PreH15 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH16 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def longest_common_sequence_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1))) (PreH11 : ((j + 1) <= (n + 1))) (PreH12 : ((0 : Int) <= ((stride * i) + (j + 1)))) (PreH13 : (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1)))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1))) (PreH15 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH16 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1))) (PreH11 : ((0 : Int) <= ((stride * i) + j))) (PreH12 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH14 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH15 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def longest_common_sequence_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1))) (PreH11 : ((0 : Int) <= ((stride * i) + j))) (PreH12 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH14 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH15 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def longest_common_sequence_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((stride * n) + n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((stride * n) + n)) ”

noncomputable def longest_common_sequence_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** ((( &( "i" ) )) # Int |->_)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((stride * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (stride * n)) ”

noncomputable def longest_common_sequence_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (((@Zlength Int) (ys)) = n)) ,
  (intArray.undef_full ( &( "table" ) ) 1002001)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  EX mixed_table : (List (Option Int)), EX table_l : (List Int),
  “ ((n + 1) = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((n + 1) * (0 : Int))) ” &&
  “ (((n + 1) * (0 : Int)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNColumnProgress mixed_table table_l n (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : (((@Zlength Int) (xs)) = n)) (PreH4 : (((@Zlength Int) (ys)) = n)) ,
  (intArray.undef_full ( &( "table" ) ) 1002001)
|--
  EX mixed_table : (List (Option Int)), EX table_l : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((n + 1) * (0 : Int))) ” &&
  “ (((n + 1) * (0 : Int)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNColumnProgress mixed_table table_l n (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
)

noncomputable def longest_common_sequence_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= (stride * i)) ” &&
  “ ((stride * i) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= (stride * i)) ” &&
  “ ((stride * i) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNColumnProgress mixed_table table_l n i) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "j" ) )) # Int |->_)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (stride <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (stride >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (stride = (n + 1))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 1000)) (PreH11 : (((@Zlength Int) (xs)) = n)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : ((0 : Int) <= (stride * i))) (PreH16 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH17 : (LCSNColumnProgress mixed_table table_l n i)) (PreH18 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH19 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  “ (((n + 1) * i) < ((n + 1) * (n + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (stride <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (stride >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (i <= n)) (PreH8 : (stride = (n + 1))) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 1000)) (PreH11 : (((@Zlength Int) (xs)) = n)) (PreH12 : (((@Zlength Int) (ys)) = n)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : ((0 : Int) <= (stride * i))) (PreH16 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH17 : (LCSNColumnProgress mixed_table table_l n i)) (PreH18 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH19 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((n + 1) * i) < ((n + 1) * (n + 1)))

noncomputable def longest_common_sequence_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) ((stride * i)) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (stride * (i + 1))) ” &&
  “ ((stride * (i + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNColumnProgress mixed_table_2 table_l_2 n (i + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ ((0 : Int) <= ((((@Zlength Int) (xs)) + 1) * (i + 1))) ” &&
  “ (((((@Zlength Int) (xs)) + 1) * (i + 1)) <= ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (LCSNColumnProgress ((@replace_Znth (Option Int)) (((((@Zlength Int) (xs)) + 1) * i)) (((@Option.some Int) ((0 : Int)))) (mixed_table)) table_l_2 ((@Zlength Int) (xs)) (i + 1)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (((((@Zlength Int) (xs)) + 1) * i)) (((@Option.some Int) ((0 : Int)))) (mixed_table)))) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (LCSNBoundaryProgress mixed_table_2 table_l_2 n 1) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNColumnProgress mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (1 <= 1) ” &&
  “ (1 <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ (LCSNBoundaryProgress mixed_table table_l_2 ((@Zlength Int) (xs)) 1) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) ((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) (mixed_table)))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (LCSNBoundaryProgress mixed_table_2 table_l_2 n (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ (LCSNBoundaryProgress ((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) (mixed_table)) table_l_2 ((@Zlength Int) (xs)) (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (j) (((@Option.some Int) ((0 : Int)))) (mixed_table)))) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= (stride * 1)) ” &&
  “ ((stride * 1) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n 1) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** ((( &( "j" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (1 <= 1) ” &&
  “ (1 <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ ((0 : Int) <= ((((@Zlength Int) (xs)) + 1) * 1)) ” &&
  “ (((((@Zlength Int) (xs)) + 1) * 1) <= ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (LCSNRowsProgress xs ys mixed_table table_l_2 ((@Zlength Int) (xs)) 1) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + 1)) ” &&
  “ (((stride * i) + 1) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i 1) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (1 <= 1) ” &&
  “ (1 <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ ((0 : Int) <= (((((@Zlength Int) (xs)) + 1) * i) + 1)) ” &&
  “ ((((((@Zlength Int) (xs)) + 1) * i) + 1) <= ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l_2 ((@Zlength Int) (xs)) i 1) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1))) (PreH11 : ((0 : Int) <= ((stride * i) + j))) (PreH12 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH14 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH15 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x" ) )) # Ptr |-> (x))
  ** ((( &( "y" ) )) # Ptr |-> (y))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Int) (xs)) = n)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1))) (PreH19 : ((0 : Int) <= ((stride * i) + j))) (PreH20 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH22 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH23 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  “ ((((n + 1) * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((((n + 1) * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((((n + 1) * i) + j) < ((n + 1) * (n + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Int) (xs)) = n)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1))) (PreH19 : ((0 : Int) <= ((stride * i) + j))) (PreH20 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH22 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH23 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((((n + 1) * (i - 1)) + j) < ((n + 1) * (n + 1)))

noncomputable def longest_common_sequence_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Int) (xs)) = n)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1))) (PreH19 : ((0 : Int) <= ((stride * i) + j))) (PreH20 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH22 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH23 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((((n + 1) * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))

noncomputable def longest_common_sequence_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (stride <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (j >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (stride >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (stride = (n + 1))) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 1000)) (PreH13 : (((@Zlength Int) (xs)) = n)) (PreH14 : (((@Zlength Int) (ys)) = n)) (PreH15 : (1 <= i)) (PreH16 : (i <= n)) (PreH17 : (1 <= j)) (PreH18 : (j <= (n + 1))) (PreH19 : ((0 : Int) <= ((stride * i) + j))) (PreH20 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH21 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH22 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH23 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((((n + 1) * i) + j) < ((n + 1) * (n + 1)))

noncomputable def longest_common_sequence_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.undef_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> ((((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1)))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= INT_MAX)) (PreH2 : ((((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1) <= INT_MAX)) (PreH3 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) >= INT_MIN)) (PreH4 : ((((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1) >= INT_MIN)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : (1 <= j)) (PreH8 : (j <= n)) (PreH9 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH12 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH13 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH14 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH15 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH16 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH17 : ((0 : Int) <= (i - 1))) (PreH18 : ((i - 1) < n)) (PreH19 : ((0 : Int) <= (j - 1))) (PreH20 : ((j - 1) < n)) (PreH21 : ((0 : Int) <= ((stride * i) + j))) (PreH22 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH24 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH26 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH27 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH28 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Int) (xs)) = n)) (PreH36 : (((@Zlength Int) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : ((0 : Int) <= ((stride * i) + j))) (PreH42 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH44 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH45 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> ((((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) + 1)))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
)

noncomputable def longest_common_sequence_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.undef_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))) >= INT_MIN)) (PreH4 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH11 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH12 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH14 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH15 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH16 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH17 : ((0 : Int) <= (i - 1))) (PreH18 : ((i - 1) < n)) (PreH19 : ((0 : Int) <= (j - 1))) (PreH20 : ((j - 1) < n)) (PreH21 : ((0 : Int) <= ((stride * i) + j))) (PreH22 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH24 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH26 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH27 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH28 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Int) (xs)) = n)) (PreH36 : (((@Zlength Int) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : ((0 : Int) <= ((stride * i) + j))) (PreH42 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH44 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH45 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
)

noncomputable def longest_common_sequence_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.undef_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** ((( &( "above" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** ((( &( "left" ) )) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** ((( &( "above" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))) <= INT_MAX)) (PreH3 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= INT_MIN)) (PreH4 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))) >= INT_MIN)) (PreH5 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH11 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH12 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH14 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH15 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH16 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH17 : ((0 : Int) <= (i - 1))) (PreH18 : ((i - 1) < n)) (PreH19 : ((0 : Int) <= (j - 1))) (PreH20 : ((j - 1) < n)) (PreH21 : ((0 : Int) <= ((stride * i) + j))) (PreH22 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH24 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH26 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH27 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH28 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH29 : (n <= INT_MAX)) (PreH30 : (n >= INT_MIN)) (PreH31 : (j <= n)) (PreH32 : (stride = (n + 1))) (PreH33 : ((0 : Int) <= n)) (PreH34 : (n <= 1000)) (PreH35 : (((@Zlength Int) (xs)) = n)) (PreH36 : (((@Zlength Int) (ys)) = n)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : ((0 : Int) <= ((stride * i) + j))) (PreH42 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH43 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH44 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH45 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
)

noncomputable def longest_common_sequence_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1))) (PreH11 : ((j + 1) <= (n + 1))) (PreH12 : ((0 : Int) <= ((stride * i) + (j + 1)))) (PreH13 : (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1)))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1))) (PreH15 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH16 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + (j + 1))) ” &&
  “ (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table_2 table_l_2 n i (j + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : (1 <= j)) (PreH9 : (j <= n)) (PreH10 : (1 <= (j + 1))) (PreH11 : ((j + 1) <= (n + 1))) (PreH12 : ((0 : Int) <= ((stride * i) + (j + 1)))) (PreH13 : (((stride * i) + (j + 1)) <= ((n + 1) * (n + 1)))) (PreH14 : (LCSNRowProgress xs ys mixed_table table_l n i (j + 1))) (PreH15 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH16 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (LCSNRowProgress xs ys mixed_table table_l_2 ((@Zlength Int) (xs)) i (j + 1)) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1))) (PreH11 : ((0 : Int) <= ((stride * i) + j))) (PreH12 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH14 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH15 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ ((0 : Int) <= (stride * (i + 1))) ” &&
  “ ((stride * (i + 1)) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (i + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table_2)
  ** ((( &( "j" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : (1 <= j)) (PreH10 : (j <= (n + 1))) (PreH11 : ((0 : Int) <= ((stride * i) + j))) (PreH12 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH13 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH14 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH15 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  TT && emp 
|--
  EX table_l_2 : (List Int),
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (((@Zlength Int) (xs)) + 1)) ” &&
  “ ((0 : Int) <= ((((@Zlength Int) (xs)) + 1) * (i + 1))) ” &&
  “ (((((@Zlength Int) (xs)) + 1) * (i + 1)) <= ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ” &&
  “ (LCSNRowsProgress xs ys mixed_table table_l_2 ((@Zlength Int) (xs)) (i + 1)) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((((@Zlength Int) (xs)) + 1) * (((@Zlength Int) (xs)) + 1))) ”
  &&  emp
)

noncomputable def longest_common_sequence_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (n + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ” &&
  “ (LCSNTableResult xs ys n table_l_2) ” &&
  “ ((0 : Int) <= ((stride * n) + n)) ” &&
  “ (((stride * n) + n) < ((n + 1) * (n + 1))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l_2)
  ** ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= (n + 1))) (PreH9 : ((0 : Int) <= (stride * i))) (PreH10 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH11 : (LCSNRowsProgress xs ys mixed_table table_l n i)) (PreH12 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH13 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  EX mixed_table_2 : (List (Option Int)), EX table_l_2 : (List Int),
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (LCSNRowsProgress xs ys mixed_table_2 table_l_2 n (n + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table_2)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l_2)) = ((n + 1) * (n + 1))) ” &&
  “ (LCSNTableResult xs ys n table_l_2) ” &&
  “ ((0 : Int) <= ((stride * n) + n)) ” &&
  “ (((stride * n) + n) < ((n + 1) * (n + 1))) ”
  &&  (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l_2)
)

noncomputable def longest_common_sequence_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (LCSNLength xs ys (Znth ((stride * n) + n) table_l (0 : Int))) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_full ( &( "table" ) ) 1002001)
  ** ((( &( "stride" ) )) # Int |->_)
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (LCSNLength xs ys (Znth (((n + 1) * n) + n) table_l (0 : Int))) ”
  &&  (intArray.undef_full ( &( "table" ) ) 1002001)
)

noncomputable def longest_common_sequence_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (LCSNLength xs ys (Znth (((n + 1) * n) + n) table_l (0 : Int))) ”

noncomputable def longest_common_sequence_entail_wit_13_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  (intArray.undef_full ( &( "table" ) ) 1002001)

noncomputable def longest_common_sequence_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (result : Int) ,
forall (PreH1 : (LCSNLength xs ys result)) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
|--
  “ (LCSNLength xs ys result) ”
  &&  (intArray.full x n xs)
  ** (intArray.full y n ys)

noncomputable def longest_common_sequence_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= (stride * i))) (PreH2 : ((stride * i) < ((n + 1) * (n + 1)))) (PreH3 : (n <= INT_MAX)) (PreH4 : (n >= INT_MIN)) (PreH5 : (i <= n)) (PreH6 : (stride = (n + 1))) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 1000)) (PreH9 : (((@Zlength Int) (xs)) = n)) (PreH10 : (((@Zlength Int) (ys)) = n)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= (n + 1))) (PreH13 : ((0 : Int) <= (stride * i))) (PreH14 : ((stride * i) <= ((n + 1) * (n + 1)))) (PreH15 : (LCSNColumnProgress mixed_table table_l n i)) (PreH16 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH17 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= (stride * i)) ” &&
  “ ((stride * i) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= (stride * i)) ” &&
  “ ((stride * i) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNColumnProgress mixed_table table_l n i) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + ((stride * i) * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "table" ) ) (stride * i) (0 : Int) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (j : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (stride = (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : (((@Zlength Int) (xs)) = n)) (PreH6 : (((@Zlength Int) (ys)) = n)) (PreH7 : (1 <= j)) (PreH8 : (j <= (n + 1))) (PreH9 : (LCSNBoundaryProgress mixed_table table_l n j)) (PreH10 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH11 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (LCSNBoundaryProgress mixed_table table_l n j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i ( &( "table" ) ) j (0 : Int) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((x + ((i - 1) * sizeof(INT)))) # Int |-> ((Znth (i - 1) xs (0 : Int))))
  ** (intArray.missing_i x (i - 1) (0 : Int) n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= (i - 1))) (PreH2 : ((i - 1) < n)) (PreH3 : ((0 : Int) <= (j - 1))) (PreH4 : ((j - 1) < n)) (PreH5 : ((0 : Int) <= ((stride * i) + j))) (PreH6 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH7 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH8 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH9 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH10 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH11 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH12 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH13 : (n <= INT_MAX)) (PreH14 : (n >= INT_MIN)) (PreH15 : (j <= n)) (PreH16 : (stride = (n + 1))) (PreH17 : ((0 : Int) <= n)) (PreH18 : (n <= 1000)) (PreH19 : (((@Zlength Int) (xs)) = n)) (PreH20 : (((@Zlength Int) (ys)) = n)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : ((0 : Int) <= ((stride * i) + j))) (PreH26 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH27 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH28 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH29 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((y + ((j - 1) * sizeof(INT)))) # Int |-> ((Znth (j - 1) ys (0 : Int))))
  ** (intArray.missing_i y (j - 1) (0 : Int) n ys)
  ** (intArray.full x n xs)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH2 : ((0 : Int) <= (i - 1))) (PreH3 : ((i - 1) < n)) (PreH4 : ((0 : Int) <= (j - 1))) (PreH5 : ((j - 1) < n)) (PreH6 : ((0 : Int) <= ((stride * i) + j))) (PreH7 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH8 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH9 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH11 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH13 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH14 : (n <= INT_MAX)) (PreH15 : (n >= INT_MIN)) (PreH16 : (j <= n)) (PreH17 : (stride = (n + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 1000)) (PreH20 : (((@Zlength Int) (xs)) = n)) (PreH21 : (((@Zlength Int) (ys)) = n)) (PreH22 : (1 <= i)) (PreH23 : (i <= n)) (PreH24 : (1 <= j)) (PreH25 : (j <= (n + 1))) (PreH26 : ((0 : Int) <= ((stride * i) + j))) (PreH27 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH28 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH29 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH30 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))))) (PreH10 : ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))))) (PreH11 : (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n)) (PreH12 : ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) = (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "table" ) ) ((stride * i) + j) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH2 : ((0 : Int) <= (i - 1))) (PreH3 : ((i - 1) < n)) (PreH4 : ((0 : Int) <= (j - 1))) (PreH5 : ((j - 1) < n)) (PreH6 : ((0 : Int) <= ((stride * i) + j))) (PreH7 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH8 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH9 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH10 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH11 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH12 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH13 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH14 : (n <= INT_MAX)) (PreH15 : (n >= INT_MIN)) (PreH16 : (j <= n)) (PreH17 : (stride = (n + 1))) (PreH18 : ((0 : Int) <= n)) (PreH19 : (n <= 1000)) (PreH20 : (((@Zlength Int) (xs)) = n)) (PreH21 : (((@Zlength Int) (ys)) = n)) (PreH22 : (1 <= i)) (PreH23 : (i <= n)) (PreH24 : (1 <= j)) (PreH25 : (j <= (n + 1))) (PreH26 : ((0 : Int) <= ((stride * i) + j))) (PreH27 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH28 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH29 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH30 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH11 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH12 : ((0 : Int) <= (i - 1))) (PreH13 : ((i - 1) < n)) (PreH14 : ((0 : Int) <= (j - 1))) (PreH15 : ((j - 1) < n)) (PreH16 : ((0 : Int) <= ((stride * i) + j))) (PreH17 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH18 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH19 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH20 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH21 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH22 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH23 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH24 : (n <= INT_MAX)) (PreH25 : (n >= INT_MIN)) (PreH26 : (j <= n)) (PreH27 : (stride = (n + 1))) (PreH28 : ((0 : Int) <= n)) (PreH29 : (n <= 1000)) (PreH30 : (((@Zlength Int) (xs)) = n)) (PreH31 : (((@Zlength Int) (ys)) = n)) (PreH32 : (1 <= i)) (PreH33 : (i <= n)) (PreH34 : (1 <= j)) (PreH35 : (j <= (n + 1))) (PreH36 : ((0 : Int) <= ((stride * i) + j))) (PreH37 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH38 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH39 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH40 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) >= ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "table" ) ) ((stride * i) + j) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int))))) (PreH2 : (1 <= i)) (PreH3 : (i <= n)) (PreH4 : (1 <= j)) (PreH5 : (j <= n)) (PreH6 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int))) (PreH10 : (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int))))))) (PreH11 : (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int))))))) (PreH12 : ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int)))) (PreH13 : ((0 : Int) <= (i - 1))) (PreH14 : ((i - 1) < n)) (PreH15 : ((0 : Int) <= (j - 1))) (PreH16 : ((j - 1) < n)) (PreH17 : ((0 : Int) <= ((stride * i) + j))) (PreH18 : (((stride * i) + j) < ((n + 1) * (n + 1)))) (PreH19 : ((0 : Int) <= ((stride * (i - 1)) + (j - 1)))) (PreH20 : (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH21 : ((0 : Int) <= ((stride * (i - 1)) + j))) (PreH22 : (((stride * (i - 1)) + j) < ((n + 1) * (n + 1)))) (PreH23 : ((0 : Int) <= ((stride * i) + (j - 1)))) (PreH24 : (((stride * i) + (j - 1)) < ((n + 1) * (n + 1)))) (PreH25 : (n <= INT_MAX)) (PreH26 : (n >= INT_MIN)) (PreH27 : (j <= n)) (PreH28 : (stride = (n + 1))) (PreH29 : ((0 : Int) <= n)) (PreH30 : (n <= 1000)) (PreH31 : (((@Zlength Int) (xs)) = n)) (PreH32 : (((@Zlength Int) (ys)) = n)) (PreH33 : (1 <= i)) (PreH34 : (i <= n)) (PreH35 : (1 <= j)) (PreH36 : (j <= (n + 1))) (PreH37 : ((0 : Int) <= ((stride * i) + j))) (PreH38 : (((stride * i) + j) <= ((n + 1) * (n + 1)))) (PreH39 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH40 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH41 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int))) < ((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((Znth (i - 1) xs (0 : Int)) ≠ (Znth (j - 1) ys (0 : Int))) ” &&
  “ ((0 : Int) <= (i - 1)) ” &&
  “ ((i - 1) < n) ” &&
  “ ((0 : Int) <= (j - 1)) ” &&
  “ ((j - 1) < n) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + (j - 1))) ” &&
  “ (((stride * (i - 1)) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * (i - 1)) + j)) ” &&
  “ (((stride * (i - 1)) + j) < ((n + 1) * (n + 1))) ” &&
  “ ((0 : Int) <= ((stride * i) + (j - 1))) ” &&
  “ (((stride * i) + (j - 1)) < ((n + 1) * (n + 1))) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ ((0 : Int) <= ((stride * i) + j)) ” &&
  “ (((stride * i) + j) <= ((n + 1) * (n + 1))) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * i) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_missing_i ( &( "table" ) ) ((stride * i) + j) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (((( &( "table" ) ) + (((stride * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (((( &( "table" ) ) + (((stride * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((((@Zlength Int) (xs)) + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
  ** (intArray.full y n ys)
  ** (intArray.full x n xs)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (x : Int) (y : Int) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (stride : Int) ,
forall (PreH1 : (stride = (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : (((@Zlength Int) (xs)) = n)) (PreH5 : (((@Zlength Int) (ys)) = n)) (PreH6 : (LCSNRowsProgress xs ys mixed_table table_l n (n + 1))) (PreH7 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH8 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) (PreH9 : (LCSNTableResult xs ys n table_l)) (PreH10 : ((0 : Int) <= ((stride * n) + n))) (PreH11 : (((stride * n) + n) < ((n + 1) * (n + 1)))) ,
  (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.full ( &( "table" ) ) ((n + 1) * (n + 1)) table_l)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)
|--
  “ (stride = (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ (((@Zlength Int) (xs)) = n) ” &&
  “ (((@Zlength Int) (ys)) = n) ” &&
  “ (LCSNRowsProgress xs ys mixed_table table_l n (n + 1)) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (LCSNTableResult xs ys n table_l) ” &&
  “ ((0 : Int) <= ((stride * n) + n)) ” &&
  “ (((stride * n) + n) < ((n + 1) * (n + 1))) ”
  &&  (((( &( "table" ) ) + (((stride * n) + n) * sizeof(INT)))) # Int |-> ((Znth ((stride * n) + n) table_l (0 : Int))))
  ** (intArray.missing_i ( &( "table" ) ) ((stride * n) + n) (0 : Int) ((n + 1) * (n + 1)) table_l)
  ** (intArray.full x n xs)
  ** (intArray.full y n ys)
  ** (intArray.undef_seg ( &( "table" ) ) ((n + 1) * (n + 1)) 1002001)

noncomputable def longest_common_sequence_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n) ”
  &&  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n) ” &&
  “ ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ”
  &&  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
)

noncomputable def longest_common_sequence_which_implies_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int))) <= n) ”

noncomputable def longest_common_sequence_which_implies_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ ((0 : Int) <= ((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))) ”

noncomputable def longest_common_sequence_which_implies_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))) ”

noncomputable def longest_common_sequence_which_implies_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ”

noncomputable def longest_common_sequence_which_implies_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + (j - 1)) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + (j - 1)) + 1) (((n + 1) * i) + j) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + (j - 1)) + 1)) ((((n + 1) * i) + j)) (mixed_table)))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))

noncomputable def longest_common_sequence_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= n) ” &&
  “ (LCSNRowProgress xs ys mixed_table table_l n i j) ” &&
  “ (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ”
  &&  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
) ∨
(
forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ” &&
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ”
  &&  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))
)

noncomputable def longest_common_sequence_which_implies_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * i) + (j - 1))) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))) ”

noncomputable def longest_common_sequence_which_implies_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))) ”

noncomputable def longest_common_sequence_which_implies_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  “ (((@Znth (Option Int)) ((((n + 1) * i) + j)) (mixed_table) ((@Option.none Int))) = (@Option.none Int)) ”

noncomputable def longest_common_sequence_which_implies_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (xs : (List Int)) (ys : (List Int)) (n : Int) (mixed_table : (List (Option Int))) (table_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= i)) (PreH2 : (i <= n)) (PreH3 : (1 <= j)) (PreH4 : (j <= n)) (PreH5 : (LCSNRowProgress xs ys mixed_table table_l n i j)) (PreH6 : (((@Zlength (Option Int)) (mixed_table)) = ((n + 1) * (n + 1)))) (PreH7 : (((@Zlength Int) (table_l)) = ((n + 1) * (n + 1)))) ,
  (intArray.mixed_full ( &( "table" ) ) ((n + 1) * (n + 1)) mixed_table)
|--
  (intArray.mixed_seg ( &( "table" ) ) (0 : Int) (((n + 1) * (i - 1)) + j) ((@sublist (Option Int)) ((0 : Int)) ((((n + 1) * (i - 1)) + j)) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * (i - 1)) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * (i - 1)) + j)) (table_l) ((0 : Int)))))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * (i - 1)) + j) + 1) (((n + 1) * i) + (j - 1)) ((@sublist (Option Int)) (((((n + 1) * (i - 1)) + j) + 1)) ((((n + 1) * i) + (j - 1))) (mixed_table)))
  ** (((( &( "table" ) ) + ((((n + 1) * i) + (j - 1)) * sizeof(INT)))) # Int |-> (((@Znth Int) ((((n + 1) * i) + (j - 1))) (table_l) ((0 : Int)))))
  ** (intArray.undef_seg ( &( "table" ) ) (((n + 1) * i) + j) ((((n + 1) * i) + j) + 1))
  ** (intArray.mixed_seg ( &( "table" ) ) ((((n + 1) * i) + j) + 1) ((n + 1) * (n + 1)) ((@sublist (Option Int)) (((((n + 1) * i) + j) + 1)) (((n + 1) * (n + 1))) (mixed_table)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_longest_common_sequence_safety_wit_1 : longest_common_sequence_safety_wit_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_2 : longest_common_sequence_safety_wit_2 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_3 : longest_common_sequence_safety_wit_3 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_4 : longest_common_sequence_safety_wit_4 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_5 : longest_common_sequence_safety_wit_5 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_6 : longest_common_sequence_safety_wit_6 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_7 : longest_common_sequence_safety_wit_7 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_8 : longest_common_sequence_safety_wit_8 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_9 : longest_common_sequence_safety_wit_9 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_10 : longest_common_sequence_safety_wit_10 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_11 : longest_common_sequence_safety_wit_11 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_12 : longest_common_sequence_safety_wit_12 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_13 : longest_common_sequence_safety_wit_13 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_14 : longest_common_sequence_safety_wit_14 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_15 : longest_common_sequence_safety_wit_15 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_16 : longest_common_sequence_safety_wit_16 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_17 : longest_common_sequence_safety_wit_17 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_18 : longest_common_sequence_safety_wit_18 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_19 : longest_common_sequence_safety_wit_19 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_20 : longest_common_sequence_safety_wit_20 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_21 : longest_common_sequence_safety_wit_21 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_22 : longest_common_sequence_safety_wit_22 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_23 : longest_common_sequence_safety_wit_23 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_24 : longest_common_sequence_safety_wit_24 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_25 : longest_common_sequence_safety_wit_25 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_26 : longest_common_sequence_safety_wit_26 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_27 : longest_common_sequence_safety_wit_27 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_28 : longest_common_sequence_safety_wit_28 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_29 : longest_common_sequence_safety_wit_29 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_30 : longest_common_sequence_safety_wit_30 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_31 : longest_common_sequence_safety_wit_31 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_32 : longest_common_sequence_safety_wit_32 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_33 : longest_common_sequence_safety_wit_33 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_34 : longest_common_sequence_safety_wit_34 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_35 : longest_common_sequence_safety_wit_35 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_36 : longest_common_sequence_safety_wit_36 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_37 : longest_common_sequence_safety_wit_37 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_38 : longest_common_sequence_safety_wit_38 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_39 : longest_common_sequence_safety_wit_39 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_40 : longest_common_sequence_safety_wit_40 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_41 : longest_common_sequence_safety_wit_41 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_42 : longest_common_sequence_safety_wit_42 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_43 : longest_common_sequence_safety_wit_43 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_44 : longest_common_sequence_safety_wit_44 (programVariables := programVariables)
  proof_of_longest_common_sequence_safety_wit_45 : longest_common_sequence_safety_wit_45 (programVariables := programVariables)
  proof_of_longest_common_sequence_return_wit_1 : longest_common_sequence_return_wit_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_1 : longest_common_sequence_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_2 : longest_common_sequence_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_3 : longest_common_sequence_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_4 : longest_common_sequence_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_5 : longest_common_sequence_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_6 : longest_common_sequence_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_7 : longest_common_sequence_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_8 : longest_common_sequence_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_9 : longest_common_sequence_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_10 : longest_common_sequence_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_11 : longest_common_sequence_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_12 : longest_common_sequence_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_longest_common_sequence_partial_solve_wit_13 : longest_common_sequence_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_1 : longest_common_sequence_entail_wit_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_2 : longest_common_sequence_entail_wit_2 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_3 : longest_common_sequence_entail_wit_3 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_4 : longest_common_sequence_entail_wit_4 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_5 : longest_common_sequence_entail_wit_5 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_6 : longest_common_sequence_entail_wit_6 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_7 : longest_common_sequence_entail_wit_7 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_8 : longest_common_sequence_entail_wit_8 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_9_1 : longest_common_sequence_entail_wit_9_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_9_2 : longest_common_sequence_entail_wit_9_2 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_9_3 : longest_common_sequence_entail_wit_9_3 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_10 : longest_common_sequence_entail_wit_10 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_11 : longest_common_sequence_entail_wit_11 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_12 : longest_common_sequence_entail_wit_12 (programVariables := programVariables)
  proof_of_longest_common_sequence_entail_wit_13 : longest_common_sequence_entail_wit_13 (programVariables := programVariables)
  proof_of_longest_common_sequence_which_implies_wit_1 : longest_common_sequence_which_implies_wit_1 (programVariables := programVariables)
  proof_of_longest_common_sequence_which_implies_wit_2 : longest_common_sequence_which_implies_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.lcs_n.lcs_n_goal
