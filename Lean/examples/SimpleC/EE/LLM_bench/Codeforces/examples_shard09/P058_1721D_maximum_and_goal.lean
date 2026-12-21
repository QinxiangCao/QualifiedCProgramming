import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P058_1721D_maximum_and_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def feasible_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_next : (List Int)) (kb_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) ka_next)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.seg kb (0 : Int) (i + 1) kb_next)
  ** (uintArray.undef_seg kb (i + 1) n)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_next : (List Int)) (kb_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) ka_next)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.seg kb (0 : Int) (i + 1) kb_next)
  ** (uintArray.undef_seg kb (i + 1) n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH10 : (Permutation ka_values sorted_ka)) (PreH11 : (Permutation kb_values sorted_kb)) (PreH12 : ( AUXLib.mono_nondec  sorted_ka)) (PreH13 : ( AUXLib.mono_nondec  sorted_kb)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "mask" ) )) # UInt |-> (mask))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  EX ka_values : (List Int), EX kb_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values (0 : Int)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (0 : Int) ka_values)
  ** (uintArray.undef_seg ka (0 : Int) n)
  ** (uintArray.seg kb (0 : Int) (0 : Int) kb_values)
  ** (uintArray.undef_seg kb (0 : Int) n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask (@List.nil Int) (@List.nil Int) (0 : Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) ,
  (MaskedBuffersPrefix left right mask (@List.nil Int) (@List.nil Int) (0 : Int))

noncomputable def feasible_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.seg kb (0 : Int) (i + 1) (kb_values ++ ((Z.land (Z.lnot (Znth i right (0 : Int))) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg kb (i + 1) n)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
|--
  EX ka_next : (List Int), EX kb_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) ka_next)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.seg kb (0 : Int) (i + 1) kb_next)
  ** (uintArray.undef_seg kb (i + 1) n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))) (kb_values ++ ((Z.land (Z.lnot (Znth i right (0 : Int))) mask) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (MaskedBuffersPrefix left right mask (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))) (kb_values ++ ((Z.land (Z.lnot (Znth i right (0 : Int))) mask) :: (@List.nil Int))) (i + 1))

noncomputable def feasible_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_next : (List Int)) (kb_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) ka_next)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.seg kb (0 : Int) (i + 1) kb_next)
  ** (uintArray.undef_seg kb (i + 1) n)
|--
  EX ka_values : (List Int), EX kb_values : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values (i + 1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) ka_values)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.seg kb (0 : Int) (i + 1) kb_values)
  ** (uintArray.undef_seg kb (i + 1) n)

noncomputable def feasible_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) i ka_values)
  ** (uintArray.undef_seg ka i n)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n ka_values_2)
  ** (uintArray.full kb n kb_values_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (MaskedBuffersPrefix left right mask ka_values kb_values n)

noncomputable def feasible_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation kb_values l1_2)) (PreH2 : ( AUXLib.mono_nondec  l1_2)) (PreH3 : (Permutation ka_values l1)) (PreH4 : ( AUXLib.mono_nondec  l1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (((@Zlength Int) (right)) = n)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) ,
  (uintArray.full kb n l1_2)
  ** (uintArray.full ka n l1)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka : (List Int), EX sorted_kb : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation kb_values l1_2)) (PreH2 : ( AUXLib.mono_nondec  l1_2)) (PreH3 : (Permutation ka_values l1)) (PreH4 : ( AUXLib.mono_nondec  l1)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Int) (left)))) (PreH8 : (((@Zlength Int) (right)) = n)) (PreH9 : ((0 : Int) <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 l1) ” &&
  “ (Permutation kb_values_2 l1_2) ”
  &&  emp
)

noncomputable def feasible_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH10 : (Permutation ka_values sorted_ka)) (PreH11 : (Permutation kb_values sorted_kb)) (PreH12 : ( AUXLib.mono_nondec  sorted_ka)) (PreH13 : ( AUXLib.mono_nondec  sorted_kb)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka_2 : (List Int), EX sorted_kb_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka_2) ” &&
  “ (Permutation kb_values_2 sorted_kb_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb_2) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_ka_2)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_kb_2))) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka_2)
  ** (uintArray.full kb n sorted_kb_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH10 : (Permutation ka_values sorted_ka)) (PreH11 : (Permutation kb_values sorted_kb)) (PreH12 : ( AUXLib.mono_nondec  sorted_ka)) (PreH13 : ( AUXLib.mono_nondec  sorted_kb)) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (left))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_ka)) = ((@sublist Int) ((0 : Int)) ((0 : Int)) (sorted_kb))) ”
  &&  emp
)

noncomputable def feasible_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int), EX sorted_ka_2 : (List Int), EX sorted_kb_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n) ” &&
  “ (Permutation ka_values_2 sorted_ka_2) ” &&
  “ (Permutation kb_values_2 sorted_kb_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka_2) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb_2) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_ka_2)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_kb_2))) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka_2)
  ** (uintArray.full kb n sorted_kb_2)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) = (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  TT && emp 
|--
  EX ka_values_2 : (List Int), EX kb_values_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (left))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Int) (left))) ” &&
  “ (Permutation ka_values_2 sorted_ka) ” &&
  “ (Permutation kb_values_2 sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_ka)) = ((@sublist Int) ((0 : Int)) ((i + 1)) (sorted_kb))) ”
  &&  emp
)

noncomputable def feasible_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 = 1) -> (MaskFeasible left right mask)) ” &&
  “ ((1 = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ ((1 = 1) -> (MaskFeasible left right mask)) ”
  &&  (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
)

noncomputable def feasible_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ ((1 = 1) -> (MaskFeasible left right mask)) ”

noncomputable def feasible_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)

noncomputable def feasible_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) = 1) -> (MaskFeasible left right mask)) ” &&
  “ (((0 : Int) = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”
  &&  (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
)

noncomputable def feasible_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
|--
  “ (((0 : Int) = (0 : Int)) -> ¬((MaskFeasible left right mask))) ”

noncomputable def feasible_return_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth i sorted_ka (0 : Int)) ≠ (Znth i sorted_kb (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH14 : (Permutation ka_values sorted_ka)) (PreH15 : (Permutation kb_values sorted_kb)) (PreH16 : ( AUXLib.mono_nondec  sorted_ka)) (PreH17 : ( AUXLib.mono_nondec  sorted_kb)) (PreH18 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full kb n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
|--
  (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)

noncomputable def feasible_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) i ka_values)
  ** (uintArray.undef_seg ka i n)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values i) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt |-> ((Znth i left (0 : Int))))
  ** (uintArray.missing_i a i (0 : Int) n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) i ka_values)
  ** (uintArray.undef_seg ka i n)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)

noncomputable def feasible_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) i ka_values)
  ** (uintArray.undef_seg ka i n)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values i) ”
  &&  (((ka + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) i ka_values)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)

noncomputable def feasible_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values i) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt |-> ((Znth i right (0 : Int))))
  ** (uintArray.missing_i b i (0 : Int) n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)

noncomputable def feasible_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i)) ,
  (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
  ** (uintArray.seg kb (0 : Int) i kb_values)
  ** (uintArray.undef_seg kb i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values i) ”
  &&  (((kb + (i * sizeof(UINT)))) # UInt |->_)
  ** (uintArray.undef_seg kb (i + 1) n)
  ** (uintArray.full b n right)
  ** (uintArray.seg ka (0 : Int) (i + 1) (ka_values ++ ((Z.land (Znth i left (0 : Int)) mask) :: (@List.nil Int))))
  ** (uintArray.undef_seg ka (i + 1) n)
  ** (uintArray.full a n left)
  ** (uintArray.seg kb (0 : Int) i kb_values)

noncomputable def feasible_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : ((0 : Int) <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n ka_values)
  ** (uintArray.full kb n kb_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ”
  &&  (uintArray.full ka n ka_values)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full kb n kb_values)

noncomputable def feasible_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (l1 : (List Int)) ,
forall (PreH1 : (Permutation ka_values l1)) (PreH2 : ( AUXLib.mono_nondec  l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) (PreH7 : ((0 : Int) <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH10 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH11 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) ,
  (uintArray.full ka n l1)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full kb n kb_values)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (Permutation ka_values l1) ” &&
  “ ( AUXLib.mono_nondec  l1) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ”
  &&  (uintArray.full kb n kb_values)
  ** (uintArray.full ka n l1)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)

noncomputable def feasible_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full kb n sorted_kb)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ” &&
  “ (Permutation ka_values sorted_ka) ” &&
  “ (Permutation kb_values sorted_kb) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb))) ”
  &&  (((ka + (i * sizeof(UINT)))) # UInt |-> ((Znth i sorted_ka (0 : Int))))
  ** (uintArray.missing_i ka i (0 : Int) n sorted_ka)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full kb n sorted_kb)

noncomputable def feasible_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (mask : Int) (ka : Int) (kb : Int) (ka_values : (List Int)) (kb_values : (List Int)) (sorted_ka : (List Int)) (sorted_kb : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : ((0 : Int) <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH9 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n)) (PreH13 : (Permutation ka_values sorted_ka)) (PreH14 : (Permutation kb_values sorted_kb)) (PreH15 : ( AUXLib.mono_nondec  sorted_ka)) (PreH16 : ( AUXLib.mono_nondec  sorted_kb)) (PreH17 : (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb)))) ,
  (uintArray.full ka n sorted_ka)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full kb n sorted_kb)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask < 1073741824) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n) ” &&
  “ (Permutation ka_values sorted_ka) ” &&
  “ (Permutation kb_values sorted_kb) ” &&
  “ ( AUXLib.mono_nondec  sorted_ka) ” &&
  “ ( AUXLib.mono_nondec  sorted_kb) ” &&
  “ (((@sublist Int) ((0 : Int)) (i) (sorted_ka)) = ((@sublist Int) ((0 : Int)) (i) (sorted_kb))) ”
  &&  (((kb + (i * sizeof(UINT)))) # UInt |-> ((Znth i sorted_kb (0 : Int))))
  ** (uintArray.missing_i kb i (0 : Int) n sorted_kb)
  ** (uintArray.full ka n sorted_ka)
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  ((( &( "ans" ) )) # UInt |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  ((( &( "bit" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # UInt |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ (29 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 29) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH7 : ((-1) <= bit)) (PreH8 : (bit <= 29)) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans < 1073741824)) (PreH11 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH12 : ((0 : Int) <= bit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (left)))) (PreH4 : (((@Zlength Int) (right)) = n)) (PreH5 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH7 : ((-1) <= bit)) (PreH8 : (bit <= 29)) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans < 1073741824)) (PreH11 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH12 : (bit = (-1))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : ((0 : Int) <= bit)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ False ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
|--
  “ False ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : ((0 : Int) <= bit)) ,
  ((( &( "cand" ) )) # UInt |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ (bit <= 31) ” &&
  “ ((0 : Int) <= bit) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval ≠ (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
|--
  “ ((bit - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bit - 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval ≠ (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval = (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
|--
  “ ((bit - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bit - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval = (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= 29) ” &&
  “ (29 <= 29) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right 29 (0 : Int)) ” &&
  “ ((0 : Int) <= 29) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  TT && emp 
|--
  “ (GreedyMaskPrefixOptimal left right 29 (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824)))) (PreH5 : (n = ((@Zlength Int) (left)))) (PreH6 : (((@Zlength Int) (right)) = n)) ,
  (GreedyMaskPrefixOptimal left right 29 (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : ((0 : Int) <= bit)) ,
  ((( &( "cand" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (ans <= UINT_MAX) ” &&
  “ (ans >= (0 : Int)) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (bit >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= bit) ” &&
  “ (bit <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right bit ans) ” &&
  “ ((0 : Int) <= bit) ”
  &&  ((( &( "cand" ) )) # UInt |-> ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "b" ) )) # Ptr |-> (b))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ka" ) )) # Ptr |-> (ka))
  ** ((( &( "kb" ) )) # Ptr |-> (kb))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "ans" ) )) # UInt |-> (ans))
  ** (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (ans <= UINT_MAX)) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) <= UINT_MAX)) (PreH3 : (ans >= (0 : Int))) (PreH4 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) >= (0 : Int))) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Int) (left)))) (PreH13 : (((@Zlength Int) (right)) = n)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH21 : ((0 : Int) <= bit)) ,
  TT && emp 
|--
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (ans <= UINT_MAX)) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) <= UINT_MAX)) (PreH3 : (ans >= (0 : Int))) (PreH4 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) >= (0 : Int))) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Int) (left)))) (PreH13 : (((@Zlength Int) (right)) = n)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH21 : ((0 : Int) <= bit)) ,
  ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval ≠ (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
|--
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((0 : Int) <= (bit - 1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((bit - 1) = (-1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))))) (PreH4 : ((retval = (0 : Int)) -> ¬((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))))) (PreH5 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= (0 : Int))) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= (0 : Int))) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Int) (left)))) (PreH17 : (((@Zlength Int) (right)) = n)) (PreH18 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH19 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : ((0 : Int) <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (retval = (0 : Int))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
|--
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) ans) ” &&
  “ ((0 : Int) <= (bit - 1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n))
  ||
  (“ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right (bit - 1) ans) ” &&
  “ ((bit - 1) = (-1)) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.Spec  left right ans) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.full_shape ka n)
  ** (uintArray.full_shape kb n)
) ∨
(
forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.Spec  left right ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (n : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : (bit < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (left)))) (PreH5 : (((@Zlength Int) (right)) = n)) (PreH6 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH7 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH13 : (bit = (-1))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.Spec  left right ans)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (left : (List Int)) (right : (List Int)) (a : Int) (b : Int) (n : Int) (ka : Int) (kb : Int) (bit : Int) (ans : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH3 : (ans <= UINT_MAX)) (PreH4 : (ans >= (0 : Int))) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= (0 : Int))) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Int) (left)))) (PreH13 : (((@Zlength Int) (right)) = n)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824)))) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans)) (PreH21 : ((0 : Int) <= bit)) ,
  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i left (0 : Int))) ∧ ((Znth i left (0 : Int)) < 1073741824))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i right (0 : Int))) ∧ ((Znth i right (0 : Int)) < 1073741824))) ” &&
  “ ((0 : Int) <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ” &&
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ” &&
  “ (ans <= UINT_MAX) ” &&
  “ (ans >= (0 : Int)) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (bit >= (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (left))) ” &&
  “ (((@Zlength Int) (right)) = n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j left (0 : Int))) ∧ ((Znth j left (0 : Int)) < 1073741824))) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((0 : Int) <= (Znth j right (0 : Int))) ∧ ((Znth j right (0 : Int)) < 1073741824))) ” &&
  “ ((-1) <= bit) ” &&
  “ (bit <= 29) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < 1073741824) ” &&
  “ (GreedyMaskPrefixOptimal left right bit ans) ” &&
  “ ((0 : Int) <= bit) ”
  &&  (uintArray.full a n left)
  ** (uintArray.full b n right)
  ** (uintArray.undef_full ka n)
  ** (uintArray.undef_full kb n)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_feasible_safety_wit_1 : feasible_safety_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_2 : feasible_safety_wit_2 (programVariables := programVariables)
  proof_of_feasible_safety_wit_3 : feasible_safety_wit_3 (programVariables := programVariables)
  proof_of_feasible_safety_wit_4 : feasible_safety_wit_4 (programVariables := programVariables)
  proof_of_feasible_safety_wit_5 : feasible_safety_wit_5 (programVariables := programVariables)
  proof_of_feasible_safety_wit_6 : feasible_safety_wit_6 (programVariables := programVariables)
  proof_of_feasible_safety_wit_7 : feasible_safety_wit_7 (programVariables := programVariables)
  proof_of_feasible_safety_wit_8 : feasible_safety_wit_8 (programVariables := programVariables)
  proof_of_feasible_entail_wit_3 : feasible_entail_wit_3 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_8 : feasible_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2 : feasible_entail_wit_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4 : feasible_entail_wit_4 (programVariables := programVariables)
  proof_of_feasible_entail_wit_5 : feasible_entail_wit_5 (programVariables := programVariables)
  proof_of_feasible_entail_wit_6 : feasible_entail_wit_6 (programVariables := programVariables)
  proof_of_feasible_entail_wit_7 : feasible_entail_wit_7 (programVariables := programVariables)
  proof_of_feasible_return_wit_1 : feasible_return_wit_1 (programVariables := programVariables)
  proof_of_feasible_return_wit_2 : feasible_return_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_goal
