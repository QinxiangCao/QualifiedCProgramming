import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program
import SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program
open SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance rmq_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def build_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st0 : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((INT_MIN))) l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) l)) ,
  ((( &( "idx" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= idx)) (PreH7 : (idx <= (n * K))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((n * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n * K)) ”

noncomputable def build_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx < (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx < (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (idx) ((0 : Int)) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full arr n l)
|--
  “ ((idx + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (idx + 1)) ”

noncomputable def build_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx < (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (idx) ((0 : Int)) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "idx" ) )) # Int |-> (idx))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx >= (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((i * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * K)) ”

noncomputable def build_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) ((i * K)) ((Znth i l (0 : Int))) (st_l)))
  ** (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) ((i * K)) ((Znth i l (0 : Int))) (st_l)))
  ** (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  ((( &( "half" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "half" ) )) # Int |-> (1))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |-> (2))
  ** ((( &( "half" ) )) # Int |-> (1))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def build_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j)) (PreH13 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((i + len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + len)) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j)) (PreH13 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((i + len) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + len)) ”
)

noncomputable def build_safety_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j)) (PreH13 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((i + len) <= INT_MAX) ”

noncomputable def build_safety_wit_14_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (STBuiltBeforeLevel l st_l K n j)) (PreH13 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((INT_MIN) <= (i + len)) ”

noncomputable def build_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((((i * K) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i * K) + j) - 1)) ”

noncomputable def build_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (((i * K) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * K) + j)) ”

noncomputable def build_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((i * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * K)) ”

noncomputable def build_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (((((i + half) * K) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i + half) * K) + j) - 1)) ”

noncomputable def build_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((((i + half) * K) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i + half) * K) + j)) ”

noncomputable def build_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (((i + half) * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i + half) * K)) ”

noncomputable def build_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((i + half) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + half)) ”

noncomputable def build_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** ((( &( "b" ) )) # Int |-> ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (((i * K) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * K) + j)) ”

noncomputable def build_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** ((( &( "b" ) )) # Int |-> ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((i * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * K)) ”

noncomputable def build_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** ((( &( "b" ) )) # Int |-> ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (((i * K) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * K) + j)) ”

noncomputable def build_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** ((( &( "b" ) )) # Int |-> ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "a" ) )) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((i * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * K)) ”

noncomputable def build_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def build_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (half))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((len * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len * 2)) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((len * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (len * 2)) ”
)

noncomputable def build_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((len * 2) <= INT_MAX) ”

noncomputable def build_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((INT_MIN) <= (len * 2)) ”

noncomputable def build_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def build_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> ((len * 2)))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def build_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "half" ) )) # Int |-> (len))
  ** ((( &( "len" ) )) # Int |-> ((len * 2)))
  ** (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def build_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st0 : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((INT_MIN))) l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (INT_MAX)) l)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st0)
|--
  EX st_l : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n * K)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)

noncomputable def build_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx < (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (idx) ((0 : Int)) (st_l)))
  ** (intArray.full arr n l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= (idx + 1)) ” &&
  “ ((idx + 1) <= (n * K)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)

noncomputable def build_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx >= (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (STBasePrefix l st_l_2 K n (0 : Int)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx >= (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  TT && emp 
|--
  “ (STBasePrefix l st_l K n (0 : Int)) ”
  &&  emp
)

noncomputable def build_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx >= (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (STBasePrefix l st_l K n (0 : Int))

noncomputable def build_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (i * K)) ” &&
  “ ((i * K) < (n * K)) ” &&
  “ (STBasePrefix l st_l_2 K n i) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  TT && emp 
|--
  “ ((i * K) < (n * K)) ”
  &&  emp
)

noncomputable def build_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  ((i * K) < (n * K))

noncomputable def build_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) ((i * K)) ((Znth i l (0 : Int))) (st_l)))
  ** (intArray.full arr n l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (STBasePrefix l st_l_2 K n (i + 1)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  TT && emp 
|--
  “ (STBasePrefix l ((@replace_Znth Int) ((i * K)) ((Znth i l (0 : Int))) (st_l)) K n (i + 1)) ”
  &&  emp
)

noncomputable def build_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (STBasePrefix l ((@replace_Znth Int) ((i * K)) ((Znth i l (0 : Int))) (st_l)) K n (i + 1))

noncomputable def build_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= K) ” &&
  “ (1 = (Power2 ((1 - 1)))) ” &&
  “ (2 = (Power2 (1))) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n 1) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  TT && emp 
|--
  “ (STBuiltBeforeLevel l st_l K n 1) ” &&
  “ (2 = (Power2 (1))) ” &&
  “ (1 = (Power2 ((1 - 1)))) ”
  &&  emp
)

noncomputable def build_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  (STBuiltBeforeLevel l st_l K n 1)

noncomputable def build_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  (2 = (Power2 (1)))

noncomputable def build_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (STBasePrefix l st_l K n i)) ,
  (1 = (Power2 ((1 - 1))))

noncomputable def build_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n j) ” &&
  “ (STLevelPrefix l st_l_2 K n j (0 : Int)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  TT && emp 
|--
  “ (STLevelPrefix l st_l K n j (0 : Int)) ”
  &&  emp
)

noncomputable def build_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j < K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  (STLevelPrefix l st_l K n j (0 : Int))

noncomputable def build_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + len) <= n) ” &&
  “ ((0 : Int) <= (((i * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((i * K) + j)) ” &&
  “ (((i * K) + j) < (n * K)) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n j) ” &&
  “ (STLevelPrefix l st_l_2 K n j i) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  TT && emp 
|--
  “ (((i * K) + j) < (n * K)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ”
  &&  emp
)

noncomputable def build_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (((i * K) + j) < (n * K))

noncomputable def build_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (((((i + half) * K) + j) - 1) < (n * K))

noncomputable def build_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((0 : Int) <= ((((i + half) * K) + j) - 1))

noncomputable def build_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) <= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((((i * K) + j) - 1) < (n * K))

noncomputable def build_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** (intArray.full arr n l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n j) ” &&
  “ (STLevelPrefix l st_l_2 K n j (i + 1)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  TT && emp 
|--
  “ (STLevelPrefix l ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j (i + 1)) ” &&
  “ (STBuiltBeforeLevel l ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j) ” &&
  “ ((i + 1) <= n) ”
  &&  emp
)

noncomputable def build_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (STLevelPrefix l ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j (i + 1))

noncomputable def build_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (STBuiltBeforeLevel l ((@replace_Znth Int) (((i * K) + j)) ((Znth (((i * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j)

noncomputable def build_entail_wit_9_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  ((i + 1) <= n)

noncomputable def build_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)))
  ** (intArray.full arr n l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n j) ” &&
  “ (STLevelPrefix l st_l_2 K n j (i + 1)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  TT && emp 
|--
  “ (STLevelPrefix l ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j (i + 1)) ” &&
  “ (STBuiltBeforeLevel l ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j) ” &&
  “ ((i + 1) <= n) ”
  &&  emp
)

noncomputable def build_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (STLevelPrefix l ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j (i + 1))

noncomputable def build_entail_wit_9_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (STBuiltBeforeLevel l ((@replace_Znth Int) (((i * K) + j)) ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) (st_l)) K n j)

noncomputable def build_entail_wit_9_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  ((i + 1) <= n)

noncomputable def build_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= K) ” &&
  “ (len = (Power2 (((j + 1) - 1)))) ” &&
  “ ((len * 2) = (Power2 ((j + 1)))) ” &&
  “ (STBuiltBeforeLevel l st_l_2 K n (j + 1)) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  TT && emp 
|--
  “ (STBuiltBeforeLevel l st_l K n (j + 1)) ” &&
  “ ((len * 2) = (Power2 ((j + 1)))) ” &&
  “ (len = (Power2 (((j + 1) - 1)))) ”
  &&  emp
)

noncomputable def build_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (STBuiltBeforeLevel l st_l K n (j + 1))

noncomputable def build_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  ((len * 2) = (Power2 ((j + 1))))

noncomputable def build_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((i + len) > n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (STBuiltBeforeLevel l st_l K n j)) (PreH14 : (STLevelPrefix l st_l K n j i)) ,
  (len = (Power2 (((j + 1) - 1))))

noncomputable def build_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  EX st_l_2 : (List Int),
  “ (STBuilt l st_l_2 K n) ”
  &&  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l_2)
) ∨
(
forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  TT && emp 
|--
  “ (STBuilt l st_l K n) ”
  &&  emp
)

noncomputable def build_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (K : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) ,
forall (PreH1 : (j >= K)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j <= K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : (STBuiltBeforeLevel l st_l K n j)) ,
  (STBuilt l st_l K n)

noncomputable def build_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (idx : Int) ,
forall (PreH1 : (idx < (n * K))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : ((0 : Int) <= idx)) (PreH8 : (idx <= (n * K))) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (idx < (n * K)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= idx) ” &&
  “ (idx <= (n * K)) ”
  &&  (((st + (idx * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st idx (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def build_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (i * K)) ” &&
  “ ((i * K) < (n * K)) ” &&
  “ (STBasePrefix l st_l K n i) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)
  ** (intArray.full st (n * K) st_l)

noncomputable def build_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < n)) (PreH8 : ((0 : Int) <= (i * K))) (PreH9 : ((i * K) < (n * K))) (PreH10 : (STBasePrefix l st_l K n i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (i * K)) ” &&
  “ ((i * K) < (n * K)) ” &&
  “ (STBasePrefix l st_l K n i) ”
  &&  (((st + ((i * K) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st (i * K) (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def build_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full arr n l)
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + len) <= n) ” &&
  “ ((0 : Int) <= (((i * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((i * K) + j)) ” &&
  “ (((i * K) + j) < (n * K)) ” &&
  “ (STBuiltBeforeLevel l st_l K n j) ” &&
  “ (STLevelPrefix l st_l K n j i) ”
  &&  (((st + ((((i * K) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth (((i * K) + j) - 1) st_l (0 : Int))))
  ** (intArray.missing_i st (((i * K) + j) - 1) (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def build_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (1 <= j)) (PreH7 : (j < K)) (PreH8 : (half = (Power2 ((j - 1))))) (PreH9 : (len = (Power2 (j)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : ((i + len) <= n)) (PreH12 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH13 : ((((i * K) + j) - 1) < (n * K))) (PreH14 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH15 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH16 : ((0 : Int) <= ((i * K) + j))) (PreH17 : (((i * K) + j) < (n * K))) (PreH18 : (STBuiltBeforeLevel l st_l K n j)) (PreH19 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + len) <= n) ” &&
  “ ((0 : Int) <= (((i * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((i * K) + j)) ” &&
  “ (((i * K) + j) < (n * K)) ” &&
  “ (STBuiltBeforeLevel l st_l K n j) ” &&
  “ (STLevelPrefix l st_l K n j i) ”
  &&  (((st + (((((i + half) * K) + j) - 1) * sizeof(INT)))) # Int |-> ((Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))))
  ** (intArray.missing_i st ((((i + half) * K) + j) - 1) (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def build_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** (intArray.full arr n l)
|--
  “ ((Znth (((i * K) + j) - 1) st_l (0 : Int)) >= (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + len) <= n) ” &&
  “ ((0 : Int) <= (((i * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((i * K) + j)) ” &&
  “ (((i * K) + j) < (n * K)) ” &&
  “ (STBuiltBeforeLevel l st_l K n j) ” &&
  “ (STLevelPrefix l st_l K n j i) ”
  &&  (((st + (((i * K) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st ((i * K) + j) (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def build_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (K : Int) (st : Int) (st_l : (List Int)) (j : Int) (half : Int) (len : Int) (i : Int) ,
forall (PreH1 : ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= K)) (PreH5 : (K <= 30)) (PreH6 : ((n * K) <= 1000000)) (PreH7 : (1 <= j)) (PreH8 : (j < K)) (PreH9 : (half = (Power2 ((j - 1))))) (PreH10 : (len = (Power2 (j)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : ((i + len) <= n)) (PreH13 : ((0 : Int) <= (((i * K) + j) - 1))) (PreH14 : ((((i * K) + j) - 1) < (n * K))) (PreH15 : ((0 : Int) <= ((((i + half) * K) + j) - 1))) (PreH16 : (((((i + half) * K) + j) - 1) < (n * K))) (PreH17 : ((0 : Int) <= ((i * K) + j))) (PreH18 : (((i * K) + j) < (n * K))) (PreH19 : (STBuiltBeforeLevel l st_l K n j)) (PreH20 : (STLevelPrefix l st_l K n j i)) ,
  (intArray.full st (n * K) st_l)
  ** (intArray.full arr n l)
|--
  “ ((Znth (((i * K) + j) - 1) st_l (0 : Int)) < (Znth ((((i + half) * K) + j) - 1) st_l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (1 <= j) ” &&
  “ (j < K) ” &&
  “ (half = (Power2 ((j - 1)))) ” &&
  “ (len = (Power2 (j))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + len) <= n) ” &&
  “ ((0 : Int) <= (((i * K) + j) - 1)) ” &&
  “ ((((i * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((((i + half) * K) + j) - 1)) ” &&
  “ (((((i + half) * K) + j) - 1) < (n * K)) ” &&
  “ ((0 : Int) <= ((i * K) + j)) ” &&
  “ (((i * K) + j) < (n * K)) ” &&
  “ (STBuiltBeforeLevel l st_l K n j) ” &&
  “ (STLevelPrefix l st_l K n j i) ”
  &&  (((st + (((i * K) + j) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i st ((i * K) + j) (0 : Int) (n * K) st_l)
  ** (intArray.full arr n l)

noncomputable def query_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full st (n * K) st_l)
|--
  “ (((right - left) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right - left) + 1)) ”

noncomputable def query_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def query_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  ((( &( "len" ) )) # Int |->_)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "len" ) )) # Int |-> (((right - left) + 1)))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def query_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  ((( &( "pow" ) )) # Int |->_)
  ** ((( &( "k" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "len" ) )) # Int |-> (((right - left) + 1)))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((pow * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pow * 2)) ”

noncomputable def query_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((pow * 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pow * 2)) ”

noncomputable def query_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> ((pow * 2)))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def query_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> ((pow * 2)))
  ** (intArray.full st (n * K) st_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ (((left * K) + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * K) + k)) ”

noncomputable def query_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "a" ) )) # Int |->_)
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
  ** (intArray.full st (n * K) st_l)
|--
  “ ((left * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * K)) ”

noncomputable def query_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
|--
  “ (((((right - pow) + 1) * K) + k) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((right - pow) + 1) * K) + k)) ”

noncomputable def query_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
|--
  “ ((((right - pow) + 1) * K) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((right - pow) + 1) * K)) ”

noncomputable def query_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
|--
  “ (((right - pow) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((right - pow) + 1)) ”

noncomputable def query_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
|--
  “ ((right - pow) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - pow)) ”

noncomputable def query_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  ((( &( "b" ) )) # Int |->_)
  ** (intArray.full st (n * K) st_l)
  ** ((( &( "a" ) )) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** ((( &( "st" ) )) # Ptr |-> (st))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "K" ) )) # Int |-> (K))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "len" ) )) # Int |-> (len))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "pow" ) )) # Int |-> (pow))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (n < (Power2 (K))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (((right - left) + 1) = ((right - left) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < K) ” &&
  “ (1 = (Power2 ((0 : Int)))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((right - left) + 1)) ” &&
  “ (STBuilt l st_l K n) ”
  &&  (intArray.full st (n * K) st_l)
) ∨
(
forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  TT && emp 
|--
  “ (1 = (Power2 ((0 : Int)))) ”
  &&  emp
)

noncomputable def query_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : (STBuilt l st_l K n)) ,
  (1 = (Power2 ((0 : Int))))

noncomputable def query_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (n < (Power2 (K))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (len = ((right - left) + 1)) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) < K) ” &&
  “ ((pow * 2) = (Power2 ((k + 1)))) ” &&
  “ (1 <= (pow * 2)) ” &&
  “ ((pow * 2) <= len) ” &&
  “ (STBuilt l st_l K n) ”
  &&  (intArray.full st (n * K) st_l)
) ∨
(
forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  TT && emp 
|--
  “ ((pow * 2) = (Power2 ((k + 1)))) ” &&
  “ ((k + 1) < K) ”
  &&  emp
)

noncomputable def query_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((pow * 2) = (Power2 ((k + 1))))

noncomputable def query_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) <= len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((k + 1) < K)

noncomputable def query_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (n < (Power2 (K))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (len = ((right - left) + 1)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < K) ” &&
  “ (pow = (Power2 (k))) ” &&
  “ (1 <= pow) ” &&
  “ (pow <= len) ” &&
  “ (len < (pow * 2)) ” &&
  “ ((0 : Int) <= ((left * K) + k)) ” &&
  “ (((left * K) + k) < (n * K)) ” &&
  “ ((0 : Int) <= ((((right - pow) + 1) * K) + k)) ” &&
  “ (((((right - pow) + 1) * K) + k) < (n * K)) ” &&
  “ (STBuilt l st_l K n) ”
  &&  (intArray.full st (n * K) st_l)
) ∨
(
forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  TT && emp 
|--
  “ (((((right - pow) + 1) * K) + k) < (n * K)) ” &&
  “ ((0 : Int) <= ((((right - pow) + 1) * K) + k)) ” &&
  “ (((left * K) + k) < (n * K)) ”
  &&  emp
)

noncomputable def query_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  (((((right - pow) + 1) * K) + k) < (n * K))

noncomputable def query_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  ((0 : Int) <= ((((right - pow) + 1) * K) + k))

noncomputable def query_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((pow * 2) > len)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (STBuilt l st_l K n)) ,
  (((left * K) + k) < (n * K))

noncomputable def query_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) < (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int))) ”
  &&  (intArray.full st (n * K) st_l)
) ∨
(
forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) < (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  TT && emp 
|--
  “ (RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int))) ”
  &&  emp
)

noncomputable def query_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) < (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  (RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))

noncomputable def query_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) >= (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l (0 : Int))) ”
  &&  (intArray.full st (n * K) st_l)
) ∨
(
forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) >= (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  TT && emp 
|--
  “ (RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l (0 : Int))) ”
  &&  emp
)

noncomputable def query_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : ((Znth ((left * K) + k) st_l (0 : Int)) >= (Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int)))) (PreH2 : (n <= 100000)) (PreH3 : (1 <= K)) (PreH4 : (K <= 30)) (PreH5 : ((n * K) <= 1000000)) (PreH6 : (n < (Power2 (K)))) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= right)) (PreH9 : (right < n)) (PreH10 : (len = ((right - left) + 1))) (PreH11 : ((0 : Int) <= k)) (PreH12 : (k < K)) (PreH13 : (pow = (Power2 (k)))) (PreH14 : (1 <= pow)) (PreH15 : (pow <= len)) (PreH16 : (len < (pow * 2))) (PreH17 : ((0 : Int) <= ((left * K) + k))) (PreH18 : (((left * K) + k) < (n * K))) (PreH19 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH20 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH21 : (STBuilt l st_l K n)) ,
  (RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l (0 : Int)))

noncomputable def query_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (n < (Power2 (K))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (len = ((right - left) + 1)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < K) ” &&
  “ (pow = (Power2 (k))) ” &&
  “ (1 <= pow) ” &&
  “ (pow <= len) ” &&
  “ (len < (pow * 2)) ” &&
  “ ((0 : Int) <= ((left * K) + k)) ” &&
  “ (((left * K) + k) < (n * K)) ” &&
  “ ((0 : Int) <= ((((right - pow) + 1) * K) + k)) ” &&
  “ (((((right - pow) + 1) * K) + k) < (n * K)) ” &&
  “ (STBuilt l st_l K n) ”
  &&  (((st + (((left * K) + k) * sizeof(INT)))) # Int |-> ((Znth ((left * K) + k) st_l (0 : Int))))
  ** (intArray.missing_i st ((left * K) + k) (0 : Int) (n * K) st_l)

noncomputable def query_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (st_l : (List Int)) (st : Int) (n : Int) (K : Int) (left : Int) (right : Int) (len : Int) (k : Int) (pow : Int) ,
forall (PreH1 : (n <= 100000)) (PreH2 : (1 <= K)) (PreH3 : (K <= 30)) (PreH4 : ((n * K) <= 1000000)) (PreH5 : (n < (Power2 (K)))) (PreH6 : ((0 : Int) <= left)) (PreH7 : (left <= right)) (PreH8 : (right < n)) (PreH9 : (len = ((right - left) + 1))) (PreH10 : ((0 : Int) <= k)) (PreH11 : (k < K)) (PreH12 : (pow = (Power2 (k)))) (PreH13 : (1 <= pow)) (PreH14 : (pow <= len)) (PreH15 : (len < (pow * 2))) (PreH16 : ((0 : Int) <= ((left * K) + k))) (PreH17 : (((left * K) + k) < (n * K))) (PreH18 : ((0 : Int) <= ((((right - pow) + 1) * K) + k))) (PreH19 : (((((right - pow) + 1) * K) + k) < (n * K))) (PreH20 : (STBuilt l st_l K n)) ,
  (intArray.full st (n * K) st_l)
|--
  “ (n <= 100000) ” &&
  “ (1 <= K) ” &&
  “ (K <= 30) ” &&
  “ ((n * K) <= 1000000) ” &&
  “ (n < (Power2 (K))) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (len = ((right - left) + 1)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k < K) ” &&
  “ (pow = (Power2 (k))) ” &&
  “ (1 <= pow) ” &&
  “ (pow <= len) ” &&
  “ (len < (pow * 2)) ” &&
  “ ((0 : Int) <= ((left * K) + k)) ” &&
  “ (((left * K) + k) < (n * K)) ” &&
  “ ((0 : Int) <= ((((right - pow) + 1) * K) + k)) ” &&
  “ (((((right - pow) + 1) * K) + k) < (n * K)) ” &&
  “ (STBuilt l st_l K n) ”
  &&  (((st + (((((right - pow) + 1) * K) + k) * sizeof(INT)))) # Int |-> ((Znth ((((right - pow) + 1) * K) + k) st_l (0 : Int))))
  ** (intArray.missing_i st ((((right - pow) + 1) * K) + k) (0 : Int) (n * K) st_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_build_safety_wit_1 : build_safety_wit_1 (programVariables := programVariables)
  proof_of_build_safety_wit_2 : build_safety_wit_2 (programVariables := programVariables)
  proof_of_build_safety_wit_3 : build_safety_wit_3 (programVariables := programVariables)
  proof_of_build_safety_wit_4 : build_safety_wit_4 (programVariables := programVariables)
  proof_of_build_safety_wit_5 : build_safety_wit_5 (programVariables := programVariables)
  proof_of_build_safety_wit_6 : build_safety_wit_6 (programVariables := programVariables)
  proof_of_build_safety_wit_7 : build_safety_wit_7 (programVariables := programVariables)
  proof_of_build_safety_wit_8 : build_safety_wit_8 (programVariables := programVariables)
  proof_of_build_safety_wit_9 : build_safety_wit_9 (programVariables := programVariables)
  proof_of_build_safety_wit_10 : build_safety_wit_10 (programVariables := programVariables)
  proof_of_build_safety_wit_11 : build_safety_wit_11 (programVariables := programVariables)
  proof_of_build_safety_wit_12 : build_safety_wit_12 (programVariables := programVariables)
  proof_of_build_safety_wit_13 : build_safety_wit_13 (programVariables := programVariables)
  proof_of_build_safety_wit_15 : build_safety_wit_15 (programVariables := programVariables)
  proof_of_build_safety_wit_16 : build_safety_wit_16 (programVariables := programVariables)
  proof_of_build_safety_wit_17 : build_safety_wit_17 (programVariables := programVariables)
  proof_of_build_safety_wit_18 : build_safety_wit_18 (programVariables := programVariables)
  proof_of_build_safety_wit_19 : build_safety_wit_19 (programVariables := programVariables)
  proof_of_build_safety_wit_20 : build_safety_wit_20 (programVariables := programVariables)
  proof_of_build_safety_wit_21 : build_safety_wit_21 (programVariables := programVariables)
  proof_of_build_safety_wit_22 : build_safety_wit_22 (programVariables := programVariables)
  proof_of_build_safety_wit_23 : build_safety_wit_23 (programVariables := programVariables)
  proof_of_build_safety_wit_24 : build_safety_wit_24 (programVariables := programVariables)
  proof_of_build_safety_wit_25 : build_safety_wit_25 (programVariables := programVariables)
  proof_of_build_safety_wit_26 : build_safety_wit_26 (programVariables := programVariables)
  proof_of_build_safety_wit_27 : build_safety_wit_27 (programVariables := programVariables)
  proof_of_build_safety_wit_28 : build_safety_wit_28 (programVariables := programVariables)
  proof_of_build_safety_wit_29 : build_safety_wit_29 (programVariables := programVariables)
  proof_of_build_safety_wit_30 : build_safety_wit_30 (programVariables := programVariables)
  proof_of_build_safety_wit_31 : build_safety_wit_31 (programVariables := programVariables)
  proof_of_build_safety_wit_33 : build_safety_wit_33 (programVariables := programVariables)
  proof_of_build_safety_wit_34 : build_safety_wit_34 (programVariables := programVariables)
  proof_of_build_safety_wit_35 : build_safety_wit_35 (programVariables := programVariables)
  proof_of_build_entail_wit_1 : build_entail_wit_1 (programVariables := programVariables)
  proof_of_build_entail_wit_2 : build_entail_wit_2 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_1 : build_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_2 : build_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_3 : build_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_4 : build_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_5 : build_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_6 : build_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_build_partial_solve_wit_7 : build_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_query_safety_wit_1 : query_safety_wit_1 (programVariables := programVariables)
  proof_of_query_safety_wit_2 : query_safety_wit_2 (programVariables := programVariables)
  proof_of_query_safety_wit_3 : query_safety_wit_3 (programVariables := programVariables)
  proof_of_query_safety_wit_4 : query_safety_wit_4 (programVariables := programVariables)
  proof_of_query_safety_wit_5 : query_safety_wit_5 (programVariables := programVariables)
  proof_of_query_safety_wit_6 : query_safety_wit_6 (programVariables := programVariables)
  proof_of_query_safety_wit_7 : query_safety_wit_7 (programVariables := programVariables)
  proof_of_query_safety_wit_8 : query_safety_wit_8 (programVariables := programVariables)
  proof_of_query_safety_wit_9 : query_safety_wit_9 (programVariables := programVariables)
  proof_of_query_safety_wit_10 : query_safety_wit_10 (programVariables := programVariables)
  proof_of_query_safety_wit_11 : query_safety_wit_11 (programVariables := programVariables)
  proof_of_query_safety_wit_12 : query_safety_wit_12 (programVariables := programVariables)
  proof_of_query_safety_wit_13 : query_safety_wit_13 (programVariables := programVariables)
  proof_of_query_safety_wit_14 : query_safety_wit_14 (programVariables := programVariables)
  proof_of_query_safety_wit_15 : query_safety_wit_15 (programVariables := programVariables)
  proof_of_query_safety_wit_16 : query_safety_wit_16 (programVariables := programVariables)
  proof_of_query_safety_wit_17 : query_safety_wit_17 (programVariables := programVariables)
  proof_of_query_safety_wit_18 : query_safety_wit_18 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_1 : query_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_query_partial_solve_wit_2 : query_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_build_safety_wit_14 : build_safety_wit_14 (programVariables := programVariables)
  proof_of_build_safety_wit_32 : build_safety_wit_32 (programVariables := programVariables)
  proof_of_build_entail_wit_3 : build_entail_wit_3 (programVariables := programVariables)
  proof_of_build_entail_wit_4 : build_entail_wit_4 (programVariables := programVariables)
  proof_of_build_entail_wit_5 : build_entail_wit_5 (programVariables := programVariables)
  proof_of_build_entail_wit_6 : build_entail_wit_6 (programVariables := programVariables)
  proof_of_build_entail_wit_7 : build_entail_wit_7 (programVariables := programVariables)
  proof_of_build_entail_wit_8 : build_entail_wit_8 (programVariables := programVariables)
  proof_of_build_entail_wit_9_1 : build_entail_wit_9_1 (programVariables := programVariables)
  proof_of_build_entail_wit_9_2 : build_entail_wit_9_2 (programVariables := programVariables)
  proof_of_build_entail_wit_10 : build_entail_wit_10 (programVariables := programVariables)
  proof_of_build_return_wit_1 : build_return_wit_1 (programVariables := programVariables)
  proof_of_query_entail_wit_1 : query_entail_wit_1 (programVariables := programVariables)
  proof_of_query_entail_wit_2 : query_entail_wit_2 (programVariables := programVariables)
  proof_of_query_entail_wit_3 : query_entail_wit_3 (programVariables := programVariables)
  proof_of_query_return_wit_1 : query_return_wit_1 (programVariables := programVariables)
  proof_of_query_return_wit_2 : query_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.rmq.rmq_goal
