import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
import AUXLib.MonotonicList

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program
open CF09P063
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P063_1569D_inconvenient_pairs_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def strip_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (streets)) = n)) (PreH4 : ( AUXLib.mono_inc  streets)) (PreH5 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH6 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v <= 1000000)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full s n streets)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def strip_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (streets)) = n)) (PreH4 : ( AUXLib.mono_inc  streets)) (PreH5 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH6 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v <= 1000000)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full s n streets)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (streets)) = n)) (PreH4 : ( AUXLib.mono_inc  streets)) (PreH5 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH6 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v <= 1000000)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** (intArray.full s n streets)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def strip_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def strip_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ”

noncomputable def strip_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def strip_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((((hi - lo) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def strip_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (((hi - lo) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((hi - lo) + 1)) ”

noncomputable def strip_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def strip_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strip_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def strip_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ”

noncomputable def strip_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def strip_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((((hi - lo) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def strip_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (((hi - lo) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((hi - lo) + 1)) ”

noncomputable def strip_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def strip_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strip_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def strip_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ”

noncomputable def strip_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def strip_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((((hi - lo) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def strip_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (((hi - lo) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((hi - lo) + 1)) ”

noncomputable def strip_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def strip_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def strip_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def strip_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (hi = (n - 1))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def strip_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (hi = (n - 1))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def strip_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def strip_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def strip_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def strip_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def strip_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (((@Zlength Int) (streets)) = n)) (PreH4 : ( AUXLib.mono_inc  streets)) (PreH5 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH6 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH7 : ((0 : Int) <= v)) (PreH8 : (v <= 1000000)) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth (n - 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) <= v) ” &&
  “ ((n - 1) = (n - 1)) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth ((n - 1) + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets))
  ||
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (hi_2 = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (intArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi_3 + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (intArray.full s n streets))

noncomputable def strip_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi_2 streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (intArray.full s n streets))
  ||
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi_3 + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (intArray.full s n streets))

noncomputable def strip_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets)
|--
  (EX lo_2 : Int, EX hi_2 : Int,
  “ ((0 : Int) <= (lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))) ” &&
  “ ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2)) < n) ” &&
  “ (hi_2 <= INT_MAX) ” &&
  “ (lo_2 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_2 >= INT_MIN) ” &&
  “ (lo_2 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_2 < hi_2) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_2) ” &&
  “ (lo_2 <= hi_2) ” &&
  “ (hi_2 < n) ” &&
  “ ((Znth lo_2 streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi_2 streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_2 + (Z.quot ((hi_2 - lo_2) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_2))
  ** ((( &( "hi" ) )) # Int |-> (hi_2))
  ** (intArray.full s n streets))
  ||
  (EX lo_3 : Int, EX hi_3 : Int,
  “ ((0 : Int) <= (lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))) ” &&
  “ ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2)) < n) ” &&
  “ (hi_3 <= INT_MAX) ” &&
  “ (lo_3 <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi_3 >= INT_MIN) ” &&
  “ (lo_3 >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo_3 < hi_3) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo_3) ” &&
  “ (lo_3 <= hi_3) ” &&
  “ (hi_3 < n) ” &&
  “ ((Znth lo_3 streets (0 : Int)) <= v) ” &&
  “ (hi_3 = (n - 1)) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo_3 + (Z.quot ((hi_3 - lo_3) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo_3))
  ** ((( &( "hi" ) )) # Int |-> (hi_3))
  ** (intArray.full s n streets))
  ||
  (“ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full s n streets))

noncomputable def strip_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_3_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_entail_wit_3_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int)) > v)) (PreH2 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH4 : (hi <= INT_MAX)) (PreH5 : (lo <= INT_MAX)) (PreH6 : (v <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (v >= INT_MIN)) (PreH10 : (lo < hi)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (((@Zlength Int) (streets)) = n)) (PreH14 : ( AUXLib.mono_inc  streets)) (PreH15 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH16 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH17 : ((0 : Int) <= v)) (PreH18 : (v <= 1000000)) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi < n)) (PreH22 : ((Znth lo streets (0 : Int)) <= v)) (PreH23 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))
  ||
  (“ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) + 1) streets (0 : Int))) ”
  &&  (intArray.full s n streets))

noncomputable def strip_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  TT && emp 
|--
  “ (StripIndex streets v (-1)) ”
  &&  emp
)

noncomputable def strip_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (StripIndex streets v (-1))

noncomputable def strip_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  TT && emp 
|--
  “ (StripIndex streets v (-1)) ”
  &&  emp
)

noncomputable def strip_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (StripIndex streets v (-1))

noncomputable def strip_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v (-1)) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  TT && emp 
|--
  “ (StripIndex streets v (-1)) ”
  &&  emp
)

noncomputable def strip_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) = v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (StripIndex streets v (-1))

noncomputable def strip_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  TT && emp 
|--
  “ (StripIndex streets v lo) ”
  &&  emp
)

noncomputable def strip_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (StripIndex streets v lo)

noncomputable def strip_return_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  TT && emp 
|--
  “ (StripIndex streets v lo) ”
  &&  emp
)

noncomputable def strip_return_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (hi = (n - 1))) ,
  (StripIndex streets v lo)

noncomputable def strip_return_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (StripIndex streets v lo) ”
  &&  (intArray.full s n streets)
) ∨
(
forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  TT && emp 
|--
  “ (StripIndex streets v lo) ”
  &&  emp
)

noncomputable def strip_return_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth lo streets (0 : Int)) ≠ v)) (PreH2 : (lo >= hi)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (streets)) = n)) (PreH6 : ( AUXLib.mono_inc  streets)) (PreH7 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH9 : ((0 : Int) <= v)) (PreH10 : (v <= 1000000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi < n)) (PreH14 : ((Znth lo streets (0 : Int)) <= v)) (PreH15 : (v = (Znth hi streets (0 : Int)))) ,
  (StripIndex streets v lo)

noncomputable def strip_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH2 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (streets)) = n)) (PreH13 : ( AUXLib.mono_inc  streets)) (PreH14 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH15 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= 1000000)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets (0 : Int)) <= v)) (PreH22 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (((s + ((lo + (Z.quot ((hi - lo) + 1) 2)) * sizeof(INT)))) # Int |-> ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int))))
  ** (intArray.missing_i s (lo + (Z.quot ((hi - lo) + 1) 2)) (0 : Int) n streets)

noncomputable def strip_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH2 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (streets)) = n)) (PreH13 : ( AUXLib.mono_inc  streets)) (PreH14 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH15 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= 1000000)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets (0 : Int)) <= v)) (PreH22 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (((s + ((lo + (Z.quot ((hi - lo) + 1) 2)) * sizeof(INT)))) # Int |-> ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int))))
  ** (intArray.missing_i s (lo + (Z.quot ((hi - lo) + 1) 2)) (0 : Int) n streets)

noncomputable def strip_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH2 : ((lo + (Z.quot ((hi - lo) + 1) 2)) < n)) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (v <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (v >= INT_MIN)) (PreH9 : (lo < hi)) (PreH10 : (2 <= n)) (PreH11 : (n <= 200000)) (PreH12 : (((@Zlength Int) (streets)) = n)) (PreH13 : ( AUXLib.mono_inc  streets)) (PreH14 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH15 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH16 : ((0 : Int) <= v)) (PreH17 : (v <= 1000000)) (PreH18 : ((0 : Int) <= lo)) (PreH19 : (lo <= hi)) (PreH20 : (hi < n)) (PreH21 : ((Znth lo streets (0 : Int)) <= v)) (PreH22 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) < n) ” &&
  “ (hi <= INT_MAX) ” &&
  “ (lo <= INT_MAX) ” &&
  “ (v <= INT_MAX) ” &&
  “ (hi >= INT_MIN) ” &&
  “ (lo >= INT_MIN) ” &&
  “ (v >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (((s + ((lo + (Z.quot ((hi - lo) + 1) 2)) * sizeof(INT)))) # Int |-> ((Znth (lo + (Z.quot ((hi - lo) + 1) 2)) streets (0 : Int))))
  ** (intArray.missing_i s (lo + (Z.quot ((hi - lo) + 1) 2)) (0 : Int) n streets)

noncomputable def strip_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v = (Znth hi streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (lo >= hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v = (Znth hi streets (0 : Int))) ”
  &&  (((s + (lo * sizeof(INT)))) # Int |-> ((Znth lo streets (0 : Int))))
  ** (intArray.missing_i s lo (0 : Int) n streets)

noncomputable def strip_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (hi = (n - 1))) ,
  (intArray.full s n streets)
|--
  “ (lo >= hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (hi = (n - 1)) ”
  &&  (((s + (lo * sizeof(INT)))) # Int |-> ((Znth lo streets (0 : Int))))
  ** (intArray.missing_i s lo (0 : Int) n streets)

noncomputable def strip_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (streets : (List Int)) (s : Int) (n : Int) (v : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Int) (streets)) = n)) (PreH5 : ( AUXLib.mono_inc  streets)) (PreH6 : ((Znth (0 : Int) streets (0 : Int)) = (0 : Int))) (PreH7 : ((Znth (n - 1) streets (0 : Int)) = 1000000)) (PreH8 : ((0 : Int) <= v)) (PreH9 : (v <= 1000000)) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi < n)) (PreH13 : ((Znth lo streets (0 : Int)) <= v)) (PreH14 : (v < (Znth (hi + 1) streets (0 : Int)))) ,
  (intArray.full s n streets)
|--
  “ (lo >= hi) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (streets)) = n) ” &&
  “ ( AUXLib.mono_inc  streets) ” &&
  “ ((Znth (0 : Int) streets (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) streets (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi < n) ” &&
  “ ((Znth lo streets (0 : Int)) <= v) ” &&
  “ (v < (Znth (hi + 1) streets (0 : Int))) ”
  &&  (((s + (lo * sizeof(INT)))) # Int |-> ((Znth lo streets (0 : Int))))
  ** (intArray.missing_i s lo (0 : Int) n streets)

noncomputable def item_less_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (grp1 < grp2)) ,
  TT && emp 
|--
  (“ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (grp1 ≠ grp2) ”
  &&  emp)
  ||
  (“ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (key1 ≠ key2) ”
  &&  emp)

noncomputable def item_less_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp
) ∨
(
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ (ItemLe4 grp1 key2 grp1 key1) ”
  &&  emp
)

noncomputable def item_less_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 >= key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  (ItemLe4 grp1 key2 grp1 key1)

noncomputable def item_less_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ (1 ≠ (0 : Int)) ” &&
  “ (ItemLe4 grp1 key1 grp2 key2) ” &&
  “ (key1 ≠ key2) ”
  &&  emp
) ∨
(
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ (ItemLe4 grp1 key1 grp1 key2) ”
  &&  emp
)

noncomputable def item_less_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (key1 < key2)) (PreH2 : (grp1 = grp2)) (PreH3 : (grp1 >= grp2)) ,
  (ItemLe4 grp1 key1 grp1 key2)

noncomputable def item_less_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (grp1 ≠ grp2)) (PreH2 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp
) ∨
(
forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (grp1 ≠ grp2)) (PreH2 : (grp1 >= grp2)) ,
  TT && emp 
|--
  “ (ItemLe4 grp2 key2 grp1 key1) ”
  &&  emp
)

noncomputable def item_less_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (grp1 : Int) (key1 : Int) (grp2 : Int) (key2 : Int) ,
forall (PreH1 : (grp1 ≠ grp2)) (PreH2 : (grp1 >= grp2)) ,
  (ItemLe4 grp2 key2 grp1 key1)

noncomputable def sift_items_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now)) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH16 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root_2) + 1)) ”

noncomputable def sift_items_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now)) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH16 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((2 * root_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root_2)) ”

noncomputable def sift_items_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now)) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH16 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_items_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation groups keys groups_now keys_now)) (PreH13 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH14 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH15 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH16 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root_2) + 1)) ”

noncomputable def sift_items_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((2 * root_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root_2)) ”

noncomputable def sift_items_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_items_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_items_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_items_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_items_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ False ”

noncomputable def sift_items_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ False ”

noncomputable def sift_items_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ False ”

noncomputable def sift_items_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_items_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_items_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_items_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)) (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)))) (PreH4 : ((0 : Int) <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups_now)) = n)) (PreH9 : (((@Zlength Int) (keys_now)) = n)) (PreH10 : ((0 : Int) <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : ((0 : Int) <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH16 : (ParallelPermutation groups keys groups_now keys_now)) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH20 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  “ False ”

noncomputable def sift_items_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  “ False ”

noncomputable def sift_items_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  “ False ”

noncomputable def sift_items_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = n)) (PreH6 : (((@Zlength Int) (keys)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root)) (PreH10 : (ExtractionFrameItems groups keys (upper + 1))) ,
  (intArray.full grp n groups)
  ** (intArray.full key n keys)
|--
  EX groups_now : (List Int), EX keys_now : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= upper) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = n)) (PreH6 : (((@Zlength Int) (keys)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root)) (PreH10 : (ExtractionFrameItems groups keys (upper + 1))) ,
  TT && emp 
|--
  “ (SiftChildrenBelowParentItems groups keys root upper root) ” &&
  “ (ParallelPermutation groups keys groups keys) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = n)) (PreH6 : (((@Zlength Int) (keys)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root)) (PreH10 : (ExtractionFrameItems groups keys (upper + 1))) ,
  (SiftChildrenBelowParentItems groups keys root upper root)

noncomputable def sift_items_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = n)) (PreH6 : (((@Zlength Int) (keys)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= upper)) (PreH9 : (HeapOrderedExceptAtFromItems groups keys root upper root)) (PreH10 : (ExtractionFrameItems groups keys (upper + 1))) ,
  (ParallelPermutation groups keys groups keys)

noncomputable def sift_items_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((((2 * root_2) + 1) + 1) > upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  (“ ((((2 * root_2) + 1) + 1) > upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))

noncomputable def sift_items_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  (“ ((((2 * root_2) + 1) + 1) > upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now))
  ||
  (“ (retval = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))

noncomputable def sift_items_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ (retval = (0 : Int)) ” &&
  “ (retval = (0 : Int)) ” &&
  “ (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))
  ||
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))

noncomputable def sift_items_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))
  ||
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))

noncomputable def sift_items_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))
  ||
  (“ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))) ” &&
  “ ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int))) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now))

noncomputable def sift_items_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2) + 1) + 1)) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) keys_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2) + 1) + 1))

noncomputable def sift_items_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2) + 1) + 1)) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)))) (PreH4 : ((Znth ((2 * root_2) + 1) groups_now (0 : Int)) ≠ (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)))) (PreH5 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH6 : (((2 * root_2) + 1) <= upper)) (PreH7 : ((0 : Int) <= upper)) (PreH8 : (upper < n)) (PreH9 : (n <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups_now)) = n)) (PreH12 : (((@Zlength Int) (keys_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= root_2)) (PreH15 : (root_2 <= upper)) (PreH16 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH17 : (((2 * root_2) + 1) <= INT_MAX)) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH20 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH21 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH23 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SelectedLargerChildItems groups_now keys_now root_2 upper (((2 * root_2) + 1) + 1))

noncomputable def sift_items_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2) + 1)) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_4_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2) + 1))

noncomputable def sift_items_entail_wit_4_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ (SelectedLargerChildItems groups_now_2 keys_now_2 root_2 upper ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2) + 1)) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_4_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int)) (Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int)) (Znth ((2 * root_2) + 1) groups_now (0 : Int)) (Znth ((2 * root_2) + 1) keys_now (0 : Int)))) (PreH4 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH5 : (((2 * root_2) + 1) <= upper)) (PreH6 : ((0 : Int) <= upper)) (PreH7 : (upper < n)) (PreH8 : (n <= cap)) (PreH9 : (cap <= 300000)) (PreH10 : (((@Zlength Int) (groups_now)) = n)) (PreH11 : (((@Zlength Int) (keys_now)) = n)) (PreH12 : ((0 : Int) <= root)) (PreH13 : (root <= root_2)) (PreH14 : (root_2 <= upper)) (PreH15 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH16 : (((2 * root_2) + 1) <= INT_MAX)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SelectedLargerChildItems groups_now keys_now root_2 upper ((2 * root_2) + 1))

noncomputable def sift_items_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth root_2 keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child) ” &&
  “ (child <= upper) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = ((@sublist Int) ((upper + 1)) (n) (keys))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (ExtractionFrameItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) (upper + 1)) ” &&
  “ (SiftChildrenBelowParentItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child) ” &&
  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child) ” &&
  “ (ParallelPermutation groups keys ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now))))) ” &&
  “ (root_2 < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = n) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = ((@sublist Int) ((upper + 1)) (n) (keys)))

noncomputable def sift_items_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = ((@sublist Int) ((upper + 1)) (n) (groups)))

noncomputable def sift_items_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (ExtractionFrameItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) (upper + 1))

noncomputable def sift_items_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SiftChildrenBelowParentItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child)

noncomputable def sift_items_entail_wit_5_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child)

noncomputable def sift_items_entail_wit_5_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (ParallelPermutation groups keys ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))

noncomputable def sift_items_entail_wit_5_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (root_2 < child)

noncomputable def sift_items_entail_wit_5_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = n)

noncomputable def sift_items_entail_wit_5_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = n)

noncomputable def sift_items_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth root_2 keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child) ” &&
  “ (child <= upper) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = ((@sublist Int) ((upper + 1)) (n) (keys))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (ExtractionFrameItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) (upper + 1)) ” &&
  “ (SiftChildrenBelowParentItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child) ” &&
  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child) ” &&
  “ (ParallelPermutation groups keys ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now))))) ” &&
  “ (root_2 < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = n) ”
  &&  emp
)

noncomputable def sift_items_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = ((@sublist Int) ((upper + 1)) (n) (keys)))

noncomputable def sift_items_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@sublist Int) ((upper + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = ((@sublist Int) ((upper + 1)) (n) (groups)))

noncomputable def sift_items_entail_wit_5_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (ExtractionFrameItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) (upper + 1))

noncomputable def sift_items_entail_wit_5_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (SiftChildrenBelowParentItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child)

noncomputable def sift_items_entail_wit_5_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))) root upper child)

noncomputable def sift_items_entail_wit_5_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (ParallelPermutation groups keys ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))

noncomputable def sift_items_entail_wit_5_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (root_2 < child)

noncomputable def sift_items_entail_wit_5_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 keys_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))))) = n)

noncomputable def sift_items_entail_wit_5_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))) = n)

noncomputable def sift_items_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 < child)) (PreH10 : (child <= upper)) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper child)) (PreH13 : (SiftChildrenBelowParentItems groups_now keys_now root upper child)) (PreH14 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH15 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH16 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now_2)) = n) ” &&
  “ (((@Zlength Int) (keys_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= child) ” &&
  “ (child <= upper) ” &&
  “ ((0 : Int) <= ((2 * child) + 1)) ” &&
  “ (((2 * child) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (SiftChildrenBelowParentItems groups_now_2 keys_now_2 root upper child) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now_2)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now_2)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_now_2)
  ** (intArray.full key n keys_now_2)

noncomputable def sift_items_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)) (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)))) (PreH4 : ((0 : Int) <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups_now)) = n)) (PreH9 : (((@Zlength Int) (keys_now)) = n)) (PreH10 : ((0 : Int) <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : ((0 : Int) <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH16 : (ParallelPermutation groups keys groups_now keys_now)) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH20 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = n) ” &&
  “ (((@Zlength Int) (keys_after)) = n) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (HeapParentsFromItems groups_after keys_after root upper) ” &&
  “ (ExtractionFrameItems groups_after keys_after (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_after)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_after)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_after)
  ** (intArray.full key n keys_after)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)) (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)))) (PreH4 : ((0 : Int) <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups_now)) = n)) (PreH9 : (((@Zlength Int) (keys_now)) = n)) (PreH10 : ((0 : Int) <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : ((0 : Int) <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH16 : (ParallelPermutation groups keys groups_now keys_now)) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH20 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (HeapParentsFromItems groups_now keys_now root upper) ”
  &&  emp
)

noncomputable def sift_items_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : (retval = (0 : Int))) (PreH3 : (ItemLe4 (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)) (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)))) (PreH4 : ((0 : Int) <= upper)) (PreH5 : (upper < n)) (PreH6 : (n <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups_now)) = n)) (PreH9 : (((@Zlength Int) (keys_now)) = n)) (PreH10 : ((0 : Int) <= root)) (PreH11 : (root <= root_2)) (PreH12 : (root_2 <= upper)) (PreH13 : ((0 : Int) <= child)) (PreH14 : (child <= upper)) (PreH15 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH16 : (ParallelPermutation groups keys groups_now keys_now)) (PreH17 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH18 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH19 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH20 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (HeapParentsFromItems groups_now keys_now root upper)

noncomputable def sift_items_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = n) ” &&
  “ (((@Zlength Int) (keys_after)) = n) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (HeapParentsFromItems groups_after keys_after root upper) ” &&
  “ (ExtractionFrameItems groups_after keys_after (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_after)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_after)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full grp n groups_after)
  ** (intArray.full key n keys_after)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  TT && emp 
|--
  “ (HeapParentsFromItems groups_now keys_now root upper) ”
  &&  emp
)

noncomputable def sift_items_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > upper)) (PreH2 : ((0 : Int) <= upper)) (PreH3 : (upper < n)) (PreH4 : (n <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_now)) = n)) (PreH7 : (((@Zlength Int) (keys_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= upper)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (HeapParentsFromItems groups_now keys_now root upper)

noncomputable def sift_items_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (((2 * root_2) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * root_2) + 1) groups_now (0 : Int))))
  ** (intArray.missing_i grp ((2 * root_2) + 1) (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (((2 * root_2) + 1) * sizeof(INT)))) # Int |-> ((Znth ((2 * root_2) + 1) keys_now (0 : Int))))
  ** (intArray.missing_i key ((2 * root_2) + 1) (0 : Int) n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + ((((2 * root_2) + 1) + 1) * sizeof(INT)))) # Int |-> ((Znth (((2 * root_2) + 1) + 1) groups_now (0 : Int))))
  ** (intArray.missing_i grp (((2 * root_2) + 1) + 1) (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + ((((2 * root_2) + 1) + 1) * sizeof(INT)))) # Int |-> ((Znth (((2 * root_2) + 1) + 1) keys_now (0 : Int))))
  ** (intArray.missing_i key (((2 * root_2) + 1) + 1) (0 : Int) n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= upper)) (PreH2 : (((2 * root_2) + 1) <= upper)) (PreH3 : ((0 : Int) <= upper)) (PreH4 : (upper < n)) (PreH5 : (n <= cap)) (PreH6 : (cap <= 300000)) (PreH7 : (((@Zlength Int) (groups_now)) = n)) (PreH8 : (((@Zlength Int) (keys_now)) = n)) (PreH9 : ((0 : Int) <= root)) (PreH10 : (root <= root_2)) (PreH11 : (root_2 <= upper)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH16 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH17 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH19 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= upper) ” &&
  “ (((2 * root_2) + 1) <= upper) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 groups_now (0 : Int))))
  ** (intArray.missing_i grp root_2 (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 keys_now (0 : Int))))
  ** (intArray.missing_i key root_2 (0 : Int) n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int |-> ((Znth child groups_now (0 : Int))))
  ** (intArray.missing_i grp child (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child keys_now (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((0 : Int) <= upper)) (PreH2 : (upper < n)) (PreH3 : (n <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_now)) = n)) (PreH6 : (((@Zlength Int) (keys_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= upper)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= upper)) (PreH12 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH13 : (ParallelPermutation groups keys groups_now keys_now)) (PreH14 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH15 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH16 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH17 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH18 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)

noncomputable def sift_items_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 groups_now (0 : Int))))
  ** (intArray.missing_i grp root_2 (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n groups_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 groups_now (0 : Int))))
  ** (intArray.missing_i grp root_2 (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int |-> ((Znth child groups_now (0 : Int))))
  ** (intArray.missing_i grp child (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp root_2 (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int |-> ((Znth child groups_now (0 : Int))))
  ** (intArray.missing_i grp child (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n groups_now)
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (root_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp root_2 (0 : Int) n groups_now)
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n ((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n ((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((grp + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key n keys_now)

noncomputable def sift_items_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 keys_now (0 : Int))))
  ** (intArray.missing_i key root_2 (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
  ** (intArray.full key n keys_now)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int |-> ((Znth root_2 keys_now (0 : Int))))
  ** (intArray.missing_i key root_2 (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child keys_now (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key root_2 (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int |-> ((Znth child keys_now (0 : Int))))
  ** (intArray.missing_i key child (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (root_2 * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key root_2 (0 : Int) n keys_now)
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n ((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 groups_now (0 : Int)) ≠ (Znth child groups_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sift_items_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (n : Int) (cap : Int) (grp : Int) (key : Int) (root : Int) (upper : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root_2 : Int) (child : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int)))) (PreH4 : ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int)))) (PreH5 : ((0 : Int) <= upper)) (PreH6 : (upper < n)) (PreH7 : (n <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups_now)) = n)) (PreH10 : (((@Zlength Int) (keys_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= root_2)) (PreH13 : (root_2 <= upper)) (PreH14 : ((0 : Int) <= child)) (PreH15 : (child <= upper)) (PreH16 : (SelectedLargerChildItems groups_now keys_now root_2 upper child)) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2)) (PreH19 : (SiftChildrenBelowParentItems groups_now keys_now root upper root_2)) (PreH20 : (ExtractionFrameItems groups_now keys_now (upper + 1))) (PreH21 : (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups)))) (PreH22 : (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys)))) ,
  (intArray.full key n ((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (ItemLe4 (Znth root_2 groups_now (0 : Int)) (Znth root_2 keys_now (0 : Int)) (Znth child groups_now (0 : Int)) (Znth child keys_now (0 : Int))) ” &&
  “ ((Znth root_2 keys_now (0 : Int)) ≠ (Znth child keys_now (0 : Int))) ” &&
  “ ((0 : Int) <= upper) ” &&
  “ (upper < n) ” &&
  “ (n <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = n) ” &&
  “ (((@Zlength Int) (keys_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= upper) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= upper) ” &&
  “ (SelectedLargerChildItems groups_now keys_now root_2 upper child) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root upper root_2) ” &&
  “ (SiftChildrenBelowParentItems groups_now keys_now root upper root_2) ” &&
  “ (ExtractionFrameItems groups_now keys_now (upper + 1)) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (groups_now)) = ((@sublist Int) ((upper + 1)) (n) (groups))) ” &&
  “ (((@sublist Int) ((upper + 1)) (n) (keys_now)) = ((@sublist Int) ((upper + 1)) (n) (keys))) ”
  &&  (((key + (child * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp n ((@replace_Znth Int) (child) ((Znth root_2 groups_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child groups_now (0 : Int))) (groups_now)))))

noncomputable def sort_items_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ (((Z.quot cnt 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot cnt 2) - 1)) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ (((Z.quot cnt 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot cnt 2) - 1)) ”
)

noncomputable def sort_items_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ (((Z.quot cnt 2) - 1) <= INT_MAX) ”

noncomputable def sort_items_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ ((INT_MIN) <= ((Z.quot cnt 2) - 1)) ”

noncomputable def sort_items_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ ((cnt ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def sort_items_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sort_items_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot cnt 2) - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
|--
  “ ((root - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (root - 1)) ”

noncomputable def sort_items_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((cnt - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt - 1)) ”

noncomputable def sort_items_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "upper" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((cnt - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt - 1)) ”

noncomputable def sort_items_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "upper" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : ((-1) <= upper)) (PreH9 : (upper < cnt)) (PreH10 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  ((( &( "t" ) )) # Int |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** ((( &( "t" ) )) # Int |-> ((Znth (0 : Int) groups_now (0 : Int))))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth (0 : Int) groups_now (0 : Int))))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full key cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth (0 : Int) keys_now (0 : Int))))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH12 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ ((upper - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (upper - 1)) ”

noncomputable def sort_items_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH12 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_items_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH12 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after (0 : Int) (upper - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1) + 1))) (PreH6 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_now)))) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups)) = cnt)) (PreH12 : (((@Zlength Int) (keys)) = cnt)) (PreH13 : (((@Zlength Int) (groups_now)) = cnt)) (PreH14 : (((@Zlength Int) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH19 : (ExtractionFrameItems groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
|--
  “ ((upper - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (upper - 1)) ”

noncomputable def sort_items_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after (0 : Int) (upper - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1) + 1))) (PreH6 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_now)))) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups)) = cnt)) (PreH12 : (((@Zlength Int) (keys)) = cnt)) (PreH13 : (((@Zlength Int) (groups_now)) = cnt)) (PreH14 : (((@Zlength Int) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH19 : (ExtractionFrameItems groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_items_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  EX groups_now : (List Int), EX keys_now : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (((Z.quot cnt 2) - 1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapParentsFromItems groups_now keys_now (((Z.quot cnt 2) - 1) + 1) (cnt - 1)) ”
  &&  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  TT && emp 
|--
  “ (HeapParentsFromItems groups keys (((Z.quot cnt 2) - 1) + 1) (cnt - 1)) ” &&
  “ (ParallelPermutation groups keys groups keys) ” &&
  “ ((-1) <= ((Z.quot cnt 2) - 1)) ”
  &&  emp
)

noncomputable def sort_items_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  (HeapParentsFromItems groups keys (((Z.quot cnt 2) - 1) + 1) (cnt - 1))

noncomputable def sort_items_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  (ParallelPermutation groups keys groups keys)

noncomputable def sort_items_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  ((-1) <= ((Z.quot cnt 2) - 1))

noncomputable def sort_items_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (root - 1)) ” &&
  “ ((root - 1) <= ((Z.quot cnt 2) - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapParentsFromItems groups_now_2 keys_now_2 ((root - 1) + 1) (cnt - 1)) ”
  &&  (intArray.full grp cnt groups_now_2)
  ** (intArray.full key cnt keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  TT && emp 
|--
  “ (HeapParentsFromItems groups_after keys_after ((root - 1) + 1) (cnt - 1)) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ”
  &&  emp
)

noncomputable def sort_items_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (HeapParentsFromItems groups_after keys_after ((root - 1) + 1) (cnt - 1))

noncomputable def sort_items_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after root (cnt - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((cnt - 1) + 1))) (PreH6 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((cnt - 1) + 1)) (cnt) (keys_now)))) (PreH8 : (root >= (0 : Int))) (PreH9 : ((0 : Int) <= cnt)) (PreH10 : (cnt <= cap)) (PreH11 : (cap <= 300000)) (PreH12 : (((@Zlength Int) (groups)) = cnt)) (PreH13 : (((@Zlength Int) (keys)) = cnt)) (PreH14 : (((@Zlength Int) (groups_now)) = cnt)) (PreH15 : (((@Zlength Int) (keys_now)) = cnt)) (PreH16 : ((-1) <= root)) (PreH17 : (root <= ((Z.quot cnt 2) - 1))) (PreH18 : (ParallelPermutation groups keys groups_now keys_now)) (PreH19 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (ParallelPermutation groups keys groups_after keys_after)

noncomputable def sort_items_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (cnt - 1)) ” &&
  “ ((cnt - 1) < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (cnt - 1)) ”
  &&  (intArray.full grp cnt groups_now_2)
  ** (intArray.full key cnt keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  TT && emp 
|--
  “ (HeapSortItemsState groups keys groups_now keys_now (cnt - 1)) ”
  &&  emp
)

noncomputable def sort_items_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (HeapSortItemsState groups keys groups_now keys_now (cnt - 1))

noncomputable def sort_items_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full key cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))))
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
  ** ((( &( "t" ) )) # Int |-> ((Znth (0 : Int) keys_now (0 : Int))))
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ (1 <= upper) ” &&
  “ (upper <= (cnt - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now_2 keys_now_2) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now_2 keys_now_2 (0 : Int) (upper - 1) (0 : Int)) ” &&
  “ (ExtractionFrameItems groups_now_2 keys_now_2 upper) ”
  &&  (intArray.full grp cnt groups_now_2)
  ** (intArray.full key cnt keys_now_2)
  ** ((( &( "t" ) )) # Int |->_)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  TT && emp 
|--
  “ (ExtractionFrameItems ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))) upper) ” &&
  “ (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))) (0 : Int) (upper - 1) (0 : Int)) ” &&
  “ (ParallelPermutation groups keys ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))))) = cnt) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))) = cnt) ”
  &&  emp
)

noncomputable def sort_items_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (ExtractionFrameItems ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))) upper)

noncomputable def sort_items_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (HeapOrderedExceptAtFromItems ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))) (0 : Int) (upper - 1) (0 : Int))

noncomputable def sort_items_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (ParallelPermutation groups keys ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))) ((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))))

noncomputable def sort_items_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (((@Zlength Int) (((@replace_Znth Int) (upper) ((Znth (0 : Int) keys_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))))) = cnt)

noncomputable def sort_items_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (((@Zlength Int) (((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))) = cnt)

noncomputable def sort_items_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after (0 : Int) (upper - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1) + 1))) (PreH6 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_now)))) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups)) = cnt)) (PreH12 : (((@Zlength Int) (keys)) = cnt)) (PreH13 : (((@Zlength Int) (groups_now)) = cnt)) (PreH14 : (((@Zlength Int) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH19 : (ExtractionFrameItems groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
|--
  EX groups_now_2 : (List Int), EX keys_now_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now_2)) = cnt) ” &&
  “ ((-1) <= (upper - 1)) ” &&
  “ ((upper - 1) < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now_2 keys_now_2 (upper - 1)) ”
  &&  (intArray.full grp cnt groups_now_2)
  ** (intArray.full key cnt keys_now_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after (0 : Int) (upper - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1) + 1))) (PreH6 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_now)))) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups)) = cnt)) (PreH12 : (((@Zlength Int) (keys)) = cnt)) (PreH13 : (((@Zlength Int) (groups_now)) = cnt)) (PreH14 : (((@Zlength Int) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH19 : (ExtractionFrameItems groups_now keys_now upper)) ,
  TT && emp 
|--
  “ (HeapSortItemsState groups keys groups_after keys_after (upper - 1)) ”
  &&  emp
)

noncomputable def sort_items_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups_now keys_now groups_after keys_after)) (PreH4 : (HeapParentsFromItems groups_after keys_after (0 : Int) (upper - 1))) (PreH5 : (ExtractionFrameItems groups_after keys_after ((upper - 1) + 1))) (PreH6 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (groups_now)))) (PreH7 : (((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_after)) = ((@sublist Int) (((upper - 1) + 1)) (cnt) (keys_now)))) (PreH8 : ((0 : Int) <= cnt)) (PreH9 : (cnt <= cap)) (PreH10 : (cap <= 300000)) (PreH11 : (((@Zlength Int) (groups)) = cnt)) (PreH12 : (((@Zlength Int) (keys)) = cnt)) (PreH13 : (((@Zlength Int) (groups_now)) = cnt)) (PreH14 : (((@Zlength Int) (keys_now)) = cnt)) (PreH15 : (1 <= upper)) (PreH16 : (upper <= (cnt - 1))) (PreH17 : (ParallelPermutation groups keys groups_now keys_now)) (PreH18 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH19 : (ExtractionFrameItems groups_now keys_now upper)) ,
  (HeapSortItemsState groups keys groups_after keys_after (upper - 1))

noncomputable def sort_items_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (ItemsIncreasing groups_after keys_after) ”
  &&  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  TT && emp 
|--
  “ (ItemsIncreasing groups_now keys_now) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ”
  &&  emp
)

noncomputable def sort_items_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (ItemsIncreasing groups_now keys_now)

noncomputable def sort_items_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (ParallelPermutation groups keys groups_now keys_now)

noncomputable def sort_items_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1) + 1)) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1) root) ” &&
  “ (root <= (cnt - 1)) ” &&
  “ ((0 : Int) <= (cnt - 1)) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= (0 : Int))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups)) = cnt)) (PreH10 : (((@Zlength Int) (keys)) = cnt)) (PreH11 : (((@Zlength Int) (groups_now)) = cnt)) (PreH12 : (((@Zlength Int) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((Z.quot cnt 2) - 1))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now)) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= (cnt - 1)) ” &&
  “ (root <= (cnt - 1)) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1) root) ” &&
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1) + 1)) ”
)

noncomputable def sort_items_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= (0 : Int))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups)) = cnt)) (PreH10 : (((@Zlength Int) (keys)) = cnt)) (PreH11 : (((@Zlength Int) (groups_now)) = cnt)) (PreH12 : (((@Zlength Int) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((Z.quot cnt 2) - 1))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now)) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= (cnt - 1)) ”

noncomputable def sort_items_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= (0 : Int))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups)) = cnt)) (PreH10 : (((@Zlength Int) (keys)) = cnt)) (PreH11 : (((@Zlength Int) (groups_now)) = cnt)) (PreH12 : (((@Zlength Int) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((Z.quot cnt 2) - 1))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now)) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (root <= (cnt - 1)) ”

noncomputable def sort_items_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= (0 : Int))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups)) = cnt)) (PreH10 : (((@Zlength Int) (keys)) = cnt)) (PreH11 : (((@Zlength Int) (groups_now)) = cnt)) (PreH12 : (((@Zlength Int) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((Z.quot cnt 2) - 1))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now)) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1) root) ”

noncomputable def sort_items_partial_solve_wit_1_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : (root >= (0 : Int))) (PreH6 : ((0 : Int) <= cnt)) (PreH7 : (cnt <= cap)) (PreH8 : (cap <= 300000)) (PreH9 : (((@Zlength Int) (groups)) = cnt)) (PreH10 : (((@Zlength Int) (keys)) = cnt)) (PreH11 : (((@Zlength Int) (groups_now)) = cnt)) (PreH12 : (((@Zlength Int) (keys_now)) = cnt)) (PreH13 : ((-1) <= root)) (PreH14 : (root <= ((Z.quot cnt 2) - 1))) (PreH15 : (ParallelPermutation groups keys groups_now keys_now)) (PreH16 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1) + 1)) ”

noncomputable def sort_items_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= root)) (PreH10 : (root <= ((Z.quot cnt 2) - 1))) (PreH11 : (ParallelPermutation groups keys groups_now keys_now)) (PreH12 : (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1))) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= (cnt - 1)) ” &&
  “ ((cnt - 1) < cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= (cnt - 1)) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now root (cnt - 1) root) ” &&
  “ (ExtractionFrameItems groups_now keys_now ((cnt - 1) + 1)) ” &&
  “ (root >= (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= root) ” &&
  “ (root <= ((Z.quot cnt 2) - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapParentsFromItems groups_now keys_now (root + 1) (cnt - 1)) ”
  &&  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  sort_items_partial_solve_wit_1_pure (programVariables := programVariables) -> sort_items_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def sort_items_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((grp + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) groups_now (0 : Int))))
  ** (intArray.missing_i grp (0 : Int) (0 : Int) cnt groups_now)
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((grp + (upper * sizeof(INT)))) # Int |-> ((Znth upper groups_now (0 : Int))))
  ** (intArray.missing_i grp upper (0 : Int) cnt groups_now)
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((grp + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp (0 : Int) (0 : Int) cnt groups_now)
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt ((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key cnt keys_now)
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((grp + (upper * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i grp upper (0 : Int) cnt ((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
  ** (intArray.full key cnt keys_now)
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) keys_now (0 : Int))))
  ** (intArray.missing_i key (0 : Int) (0 : Int) cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))

noncomputable def sort_items_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full key cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((key + (upper * sizeof(INT)))) # Int |-> ((Znth upper keys_now (0 : Int))))
  ** (intArray.missing_i key upper (0 : Int) cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))

noncomputable def sort_items_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full key cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((key + ((0 : Int) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key (0 : Int) (0 : Int) cnt keys_now)
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))

noncomputable def sort_items_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper > (0 : Int))) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups)) = cnt)) (PreH6 : (((@Zlength Int) (keys)) = cnt)) (PreH7 : (((@Zlength Int) (groups_now)) = cnt)) (PreH8 : (((@Zlength Int) (keys_now)) = cnt)) (PreH9 : ((-1) <= upper)) (PreH10 : (upper < cnt)) (PreH11 : (HeapSortItemsState groups keys groups_now keys_now upper)) ,
  (intArray.full key cnt ((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))
|--
  “ (upper > (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((-1) <= upper) ” &&
  “ (upper < cnt) ” &&
  “ (HeapSortItemsState groups keys groups_now keys_now upper) ”
  &&  (((key + (upper * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i key upper (0 : Int) cnt ((@replace_Znth Int) ((0 : Int)) ((Znth upper keys_now (0 : Int))) (keys_now)))
  ** (intArray.full grp cnt ((@replace_Znth Int) (upper) ((Znth (0 : Int) groups_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth upper groups_now (0 : Int))) (groups_now)))))

noncomputable def sort_items_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH12 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1) + 1)) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (upper >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) (PreH10 : (((@Zlength Int) (groups_now)) = cnt)) (PreH11 : (((@Zlength Int) (keys_now)) = cnt)) (PreH12 : (1 <= upper)) (PreH13 : (upper <= (cnt - 1))) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH16 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1) + 1)) ”
)

noncomputable def sort_items_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : (upper <= INT_MAX)) (PreH2 : (cnt <= INT_MAX)) (PreH3 : (upper >= INT_MIN)) (PreH4 : (cnt >= INT_MIN)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) (PreH10 : (((@Zlength Int) (groups_now)) = cnt)) (PreH11 : (((@Zlength Int) (keys_now)) = cnt)) (PreH12 : (1 <= upper)) (PreH13 : (upper <= (cnt - 1))) (PreH14 : (ParallelPermutation groups keys groups_now keys_now)) (PreH15 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH16 : (ExtractionFrameItems groups_now keys_now upper)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "upper" ) )) # Int |-> (upper))
  ** (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
  ** ((( &( "t" ) )) # Int |->_)
|--
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1) + 1)) ”

noncomputable def sort_items_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_now : (List Int)) (keys_now : (List Int)) (upper : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) (PreH6 : (((@Zlength Int) (groups_now)) = cnt)) (PreH7 : (((@Zlength Int) (keys_now)) = cnt)) (PreH8 : (1 <= upper)) (PreH9 : (upper <= (cnt - 1))) (PreH10 : (ParallelPermutation groups keys groups_now keys_now)) (PreH11 : (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int))) (PreH12 : (ExtractionFrameItems groups_now keys_now upper)) ,
  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)
|--
  “ ((0 : Int) <= (upper - 1)) ” &&
  “ ((upper - 1) < cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (upper - 1)) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int)) ” &&
  “ (ExtractionFrameItems groups_now keys_now ((upper - 1) + 1)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ (((@Zlength Int) (groups_now)) = cnt) ” &&
  “ (((@Zlength Int) (keys_now)) = cnt) ” &&
  “ (1 <= upper) ” &&
  “ (upper <= (cnt - 1)) ” &&
  “ (ParallelPermutation groups keys groups_now keys_now) ” &&
  “ (HeapOrderedExceptAtFromItems groups_now keys_now (0 : Int) (upper - 1) (0 : Int)) ” &&
  “ (ExtractionFrameItems groups_now keys_now upper) ”
  &&  (intArray.full grp cnt groups_now)
  ** (intArray.full key cnt keys_now)

noncomputable def sort_items_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  sort_items_partial_solve_wit_10_pure (programVariables := programVariables) -> sort_items_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def count_pairs_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "total" ) )) # Int64 |->_)
  ** (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_pairs_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def count_pairs_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) = (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def count_pairs_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) = (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((j - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - i)) ”

noncomputable def count_pairs_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |->_)
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((j - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - i)) ”

noncomputable def count_pairs_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
)

noncomputable def count_pairs_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ”

noncomputable def count_pairs_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”

noncomputable def count_pairs_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((((j - i) * ((j - i) - 1)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def count_pairs_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((j - i) * ((j - i) - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((j - i) * ((j - i) - 1))) ”

noncomputable def count_pairs_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((j - i) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((j - i) - 1)) ”

noncomputable def count_pairs_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def count_pairs_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
)

noncomputable def count_pairs_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 9223372036854775807) ”

noncomputable def count_pairs_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((-9223372036854775808) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”

noncomputable def count_pairs_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((((j - i) * ((j - i) - 1)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def count_pairs_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((j - i) * ((j - i) - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((j - i) * ((j - i) - 1))) ”

noncomputable def count_pairs_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((j - i) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((j - i) - 1)) ”

noncomputable def count_pairs_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((( &( "g" ) )) # Int64 |-> ((j - i)))
  ** (intArray.full grp cnt groups_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full key cnt keys_sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def count_pairs_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q < j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ False ”

noncomputable def count_pairs_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH25 : (ValueRunBoundary groups_sorted i)) (PreH26 : (ValueRunBoundary groups_sorted j)) (PreH27 : (SameValueRange groups_sorted i j)) (PreH28 : (SameValueRange keys_sorted p q)) (PreH29 : (RangeRunBoundary keys_sorted i j p)) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ False ”

noncomputable def count_pairs_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) = (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((q + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q + 1)) ”

noncomputable def count_pairs_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) = (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |->_)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((q - p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q - p)) ”

noncomputable def count_pairs_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |->_)
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((q - p) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (q - p)) ”

noncomputable def count_pairs_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
)

noncomputable def count_pairs_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ”

noncomputable def count_pairs_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”

noncomputable def count_pairs_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ ((((q - p) * ((q - p) - 1)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def count_pairs_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((q - p) * ((q - p) - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((q - p) * ((q - p) - 1))) ”

noncomputable def count_pairs_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (((q - p) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((q - p) - 1)) ”

noncomputable def count_pairs_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def count_pairs_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
)

noncomputable def count_pairs_safety_wit_31_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 9223372036854775807) ”

noncomputable def count_pairs_safety_wit_31_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((-9223372036854775808) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”

noncomputable def count_pairs_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ ((((q - p) * ((q - p) - 1)) ≠ (-9223372036854775808)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def count_pairs_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (((q - p) * ((q - p) - 1)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((q - p) * ((q - p) - 1))) ”

noncomputable def count_pairs_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (((q - p) - 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((q - p) - 1)) ”

noncomputable def count_pairs_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def count_pairs_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "same" ) )) # Int64 |-> ((q - p)))
  ** (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def count_pairs_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
|--
  EX groups_sorted : (List Int), EX keys_sorted : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (PairCountPrefix groups_sorted keys_sorted (0 : Int) (0 : Int)) ” &&
  “ (ValueRunBoundary groups_sorted (0 : Int)) ”
  &&  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  TT && emp 
|--
  “ (ValueRunBoundary groups_after (0 : Int)) ” &&
  “ (PairCountPrefix groups_after keys_after (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  (ValueRunBoundary groups_after (0 : Int))

noncomputable def count_pairs_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (groups_after)) = cnt)) (PreH2 : (((@Zlength Int) (keys_after)) = cnt)) (PreH3 : (ParallelPermutation groups keys groups_after keys_after)) (PreH4 : (ItemsIncreasing groups_after keys_after)) (PreH5 : ((0 : Int) <= cnt)) (PreH6 : (cnt <= cap)) (PreH7 : (cap <= 300000)) (PreH8 : (((@Zlength Int) (groups)) = cnt)) (PreH9 : (((@Zlength Int) (keys)) = cnt)) ,
  (PairCountPrefix groups_after keys_after (0 : Int) (0 : Int))

noncomputable def count_pairs_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i < cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (SameValueRange groups_sorted_2 i i) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i < cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  TT && emp 
|--
  “ (SameValueRange groups_sorted i i) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i < cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  (SameValueRange groups_sorted i i)

noncomputable def count_pairs_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) = (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= (j + 1)) ” &&
  “ ((j + 1) <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 i total) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (SameValueRange groups_sorted_2 i (j + 1)) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) = (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  TT && emp 
|--
  “ (SameValueRange groups_sorted i (j + 1)) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) = (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (SameValueRange groups_sorted i (j + 1))

noncomputable def count_pairs_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= j) ” &&
  “ ((j - i) = (j - i)) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j i) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ (RangeRunBoundary keys_sorted i j i) ” &&
  “ (ValueRunBoundary groups_sorted j) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (CountGroupPhase groups_sorted keys_sorted i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2)))

noncomputable def count_pairs_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (RangeRunBoundary keys_sorted i j i)

noncomputable def count_pairs_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (ValueRunBoundary groups_sorted j)

noncomputable def count_pairs_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000)

noncomputable def count_pairs_entail_wit_4_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2)))

noncomputable def count_pairs_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= i) ” &&
  “ (i <= j) ” &&
  “ ((j - i) = (j - i)) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j i) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ (RangeRunBoundary keys_sorted i j i) ” &&
  “ (ValueRunBoundary groups_sorted j) ” &&
  “ ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000) ” &&
  “ ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2))) ” &&
  “ (i < j) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (CountGroupPhase groups_sorted keys_sorted i j i (total + (Z.quot ((j - i) * ((j - i) - 1)) 2)))

noncomputable def count_pairs_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (RangeRunBoundary keys_sorted i j i)

noncomputable def count_pairs_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (ValueRunBoundary groups_sorted j)

noncomputable def count_pairs_entail_wit_4_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((total + (Z.quot ((j - i) * ((j - i) - 1)) 2)) <= 45000000000)

noncomputable def count_pairs_entail_wit_4_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  ((0 : Int) <= (total + (Z.quot ((j - i) * ((j - i) - 1)) 2)))

noncomputable def count_pairs_entail_wit_4_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : ((Znth j groups_sorted (0 : Int)) ≠ (Znth i groups_sorted (0 : Int)))) (PreH2 : (j < cnt)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < cnt)) (PreH10 : (i <= j)) (PreH11 : (j <= cnt)) (PreH12 : ((0 : Int) <= total)) (PreH13 : (total <= 45000000000)) (PreH14 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH15 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH16 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (SameValueRange groups_sorted i j)) ,
  (i < j)

noncomputable def count_pairs_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (g : Int) (total : Int) ,
forall (PreH1 : (p < j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (ValueRunBoundary groups_sorted j)) (PreH19 : (SameValueRange groups_sorted i j)) (PreH20 : (RangeRunBoundary keys_sorted i j p)) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((( &( "q" ) )) # Int |-> (p))
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_2 : Int, EX j_2 : Int, EX p_2 : Int, EX q : Int, EX g_2 : Int, EX total_2 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < j_2) ” &&
  “ (j_2 <= cnt) ” &&
  “ (i_2 <= p_2) ” &&
  “ (p_2 < j_2) ” &&
  “ (p_2 <= q) ” &&
  “ (q <= j_2) ” &&
  “ ((0 : Int) <= p_2) ” &&
  “ (p_2 < cnt) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= cnt) ” &&
  “ (q = j_2) ” &&
  “ (g_2 = (j_2 - i_2)) ” &&
  “ ((0 : Int) <= total_2) ” &&
  “ (total_2 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_2) ” &&
  “ (SameValueRange groups_sorted_2 i_2 j_2) ” &&
  “ (SameValueRange keys_sorted_2 p_2 q) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "p" ) )) # Int |-> (p_2))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "g" ) )) # Int64 |-> (g_2))
  ** ((( &( "total" ) )) # Int64 |-> (total_2))
  ** (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2))
  ||
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_3 : Int, EX j_3 : Int, EX p_3 : Int, EX q_2 : Int, EX g_3 : Int, EX total_3 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 < j_3) ” &&
  “ (j_3 <= cnt) ” &&
  “ (i_3 <= p_3) ” &&
  “ (p_3 < j_3) ” &&
  “ (p_3 <= q_2) ” &&
  “ (q_2 <= j_3) ” &&
  “ ((0 : Int) <= p_3) ” &&
  “ (p_3 < cnt) ” &&
  “ ((0 : Int) <= q_2) ” &&
  “ (q_2 <= cnt) ” &&
  “ (q_2 < j_3) ” &&
  “ (q_2 < cnt) ” &&
  “ (g_3 = (j_3 - i_3)) ” &&
  “ ((0 : Int) <= total_3) ” &&
  “ (total_3 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_3) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_3) ” &&
  “ (SameValueRange groups_sorted_2 i_3 j_3) ” &&
  “ (SameValueRange keys_sorted_2 p_3 q_2) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_3))
  ** ((( &( "j" ) )) # Int |-> (j_3))
  ** ((( &( "p" ) )) # Int |-> (p_3))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "g" ) )) # Int64 |-> (g_3))
  ** ((( &( "total" ) )) # Int64 |-> (total_3))
  ** (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2))

noncomputable def count_pairs_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) = (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full key cnt keys_sorted)
  ** ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "q" ) )) # Int |-> ((q + 1)))
  ** ((( &( "g" ) )) # Int64 |-> (g))
  ** ((( &( "total" ) )) # Int64 |-> (total))
  ** (intArray.full grp cnt groups_sorted)
|--
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_2 : Int, EX j_2 : Int, EX p_2 : Int, EX q_2 : Int, EX g_2 : Int, EX total_2 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < j_2) ” &&
  “ (j_2 <= cnt) ” &&
  “ (i_2 <= p_2) ” &&
  “ (p_2 < j_2) ” &&
  “ (p_2 <= q_2) ” &&
  “ (q_2 <= j_2) ” &&
  “ ((0 : Int) <= p_2) ” &&
  “ (p_2 < cnt) ” &&
  “ ((0 : Int) <= q_2) ” &&
  “ (q_2 <= cnt) ” &&
  “ (q_2 = j_2) ” &&
  “ (g_2 = (j_2 - i_2)) ” &&
  “ ((0 : Int) <= total_2) ” &&
  “ (total_2 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_2) ” &&
  “ (SameValueRange groups_sorted_2 i_2 j_2) ” &&
  “ (SameValueRange keys_sorted_2 p_2 q_2) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_2 j_2 p_2) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_2 j_2 p_2 total_2) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** ((( &( "p" ) )) # Int |-> (p_2))
  ** ((( &( "q" ) )) # Int |-> (q_2))
  ** ((( &( "g" ) )) # Int64 |-> (g_2))
  ** ((( &( "total" ) )) # Int64 |-> (total_2))
  ** (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2))
  ||
  (EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int), EX i_3 : Int, EX j_3 : Int, EX p_3 : Int, EX q_3 : Int, EX g_3 : Int, EX total_3 : Int,
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i_3) ” &&
  “ (i_3 < j_3) ” &&
  “ (j_3 <= cnt) ” &&
  “ (i_3 <= p_3) ” &&
  “ (p_3 < j_3) ” &&
  “ (p_3 <= q_3) ” &&
  “ (q_3 <= j_3) ” &&
  “ ((0 : Int) <= p_3) ” &&
  “ (p_3 < cnt) ” &&
  “ ((0 : Int) <= q_3) ” &&
  “ (q_3 <= cnt) ” &&
  “ (q_3 < j_3) ” &&
  “ (q_3 < cnt) ” &&
  “ (g_3 = (j_3 - i_3)) ” &&
  “ ((0 : Int) <= total_3) ” &&
  “ (total_3 <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i_3) ” &&
  “ (ValueRunBoundary groups_sorted_2 j_3) ” &&
  “ (SameValueRange groups_sorted_2 i_3 j_3) ” &&
  “ (SameValueRange keys_sorted_2 p_3 q_3) ” &&
  “ (RangeRunBoundary keys_sorted_2 i_3 j_3 p_3) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i_3 j_3 p_3 total_3) ”
  &&  ((( &( "grp" ) )) # Ptr |-> (grp))
  ** ((( &( "key" ) )) # Ptr |-> (key))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "i" ) )) # Int |-> (i_3))
  ** ((( &( "j" ) )) # Int |-> (j_3))
  ** ((( &( "p" ) )) # Int |-> (p_3))
  ** ((( &( "q" ) )) # Int |-> (q_3))
  ** ((( &( "g" ) )) # Int64 |-> (g_3))
  ** ((( &( "total" ) )) # Int64 |-> (total_3))
  ** (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2))

noncomputable def count_pairs_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= q) ” &&
  “ (q <= j) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ” &&
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j q) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j j (total - (Z.quot ((j - p) * ((j - p) - 1)) 2))) ” &&
  “ (RangeRunBoundary keys_sorted i j j) ” &&
  “ ((total - (Z.quot ((j - p) * ((j - p) - 1)) 2)) <= 45000000000) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((j - p) * ((j - p) - 1)) 2))) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (CountGroupPhase groups_sorted keys_sorted i j j (total - (Z.quot ((j - p) * ((j - p) - 1)) 2)))

noncomputable def count_pairs_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (RangeRunBoundary keys_sorted i j j)

noncomputable def count_pairs_entail_wit_7_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((total - (Z.quot ((j - p) * ((j - p) - 1)) 2)) <= 45000000000)

noncomputable def count_pairs_entail_wit_7_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q = j)) (PreH19 : (g = (j - i))) (PreH20 : ((0 : Int) <= total)) (PreH21 : (total <= 45000000000)) (PreH22 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH23 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH24 : (ValueRunBoundary groups_sorted i)) (PreH25 : (ValueRunBoundary groups_sorted j)) (PreH26 : (SameValueRange groups_sorted i j)) (PreH27 : (SameValueRange keys_sorted p q)) (PreH28 : (RangeRunBoundary keys_sorted i j p)) (PreH29 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((0 : Int) <= (total - (Z.quot ((j - p) * ((j - p) - 1)) 2)))

noncomputable def count_pairs_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full key cnt keys_sorted)
  ** (intArray.full grp cnt groups_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= q) ” &&
  “ (q <= j) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ” &&
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (ValueRunBoundary groups_sorted_2 i) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ” &&
  “ (SameValueRange groups_sorted_2 i j) ” &&
  “ (RangeRunBoundary keys_sorted_2 i j q) ” &&
  “ (CountGroupPhase groups_sorted_2 keys_sorted_2 i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  TT && emp 
|--
  “ (CountGroupPhase groups_sorted keys_sorted i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ” &&
  “ (RangeRunBoundary keys_sorted i j q) ” &&
  “ ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000) ” &&
  “ ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2))) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (CountGroupPhase groups_sorted keys_sorted i j q (total - (Z.quot ((q - p) * ((q - p) - 1)) 2)))

noncomputable def count_pairs_entail_wit_7_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (RangeRunBoundary keys_sorted i j q)

noncomputable def count_pairs_entail_wit_7_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((total - (Z.quot ((q - p) * ((q - p) - 1)) 2)) <= 45000000000)

noncomputable def count_pairs_entail_wit_7_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : ((Znth q keys_sorted (0 : Int)) ≠ (Znth p keys_sorted (0 : Int)))) (PreH2 : (q < j)) (PreH3 : ((0 : Int) <= cnt)) (PreH4 : (cnt <= cap)) (PreH5 : (cap <= 300000)) (PreH6 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH7 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= cnt)) (PreH11 : (i <= p)) (PreH12 : (p < j)) (PreH13 : (p <= q)) (PreH14 : (q <= j)) (PreH15 : ((0 : Int) <= p)) (PreH16 : (p < cnt)) (PreH17 : ((0 : Int) <= q)) (PreH18 : (q <= cnt)) (PreH19 : (q < j)) (PreH20 : (q < cnt)) (PreH21 : (g = (j - i))) (PreH22 : ((0 : Int) <= total)) (PreH23 : (total <= 45000000000)) (PreH24 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH25 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH26 : (ValueRunBoundary groups_sorted i)) (PreH27 : (ValueRunBoundary groups_sorted j)) (PreH28 : (SameValueRange groups_sorted i j)) (PreH29 : (SameValueRange keys_sorted p q)) (PreH30 : (RangeRunBoundary keys_sorted i j p)) (PreH31 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  ((0 : Int) <= (total - (Z.quot ((q - p) * ((q - p) - 1)) 2)))

noncomputable def count_pairs_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (g : Int) (total : Int) ,
forall (PreH1 : (p >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (ValueRunBoundary groups_sorted j)) (PreH19 : (SameValueRange groups_sorted i j)) (PreH20 : (RangeRunBoundary keys_sorted i j p)) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_sorted_2 : (List Int), EX keys_sorted_2 : (List Int),
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted_2)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted_2)) = cnt) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted_2 keys_sorted_2) ” &&
  “ (ItemsIncreasing groups_sorted_2 keys_sorted_2) ” &&
  “ (PairCountPrefix groups_sorted_2 keys_sorted_2 j total) ” &&
  “ (ValueRunBoundary groups_sorted_2 j) ”
  &&  (intArray.full grp cnt groups_sorted_2)
  ** (intArray.full key cnt keys_sorted_2)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (g : Int) (total : Int) ,
forall (PreH1 : (p >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (ValueRunBoundary groups_sorted j)) (PreH19 : (SameValueRange groups_sorted i j)) (PreH20 : (RangeRunBoundary keys_sorted i j p)) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  TT && emp 
|--
  “ (PairCountPrefix groups_sorted keys_sorted j total) ”
  &&  emp
)

noncomputable def count_pairs_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (g : Int) (total : Int) ,
forall (PreH1 : (p >= j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p <= j)) (PreH12 : (g = (j - i))) (PreH13 : ((0 : Int) <= total)) (PreH14 : (total <= 45000000000)) (PreH15 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH16 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH17 : (ValueRunBoundary groups_sorted i)) (PreH18 : (ValueRunBoundary groups_sorted j)) (PreH19 : (SameValueRange groups_sorted i j)) (PreH20 : (RangeRunBoundary keys_sorted i j p)) (PreH21 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (PairCountPrefix groups_sorted keys_sorted j total)

noncomputable def count_pairs_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  EX groups_after : (List Int), EX keys_after : (List Int),
  “ (((@Zlength Int) (groups_after)) = cnt) ” &&
  “ (((@Zlength Int) (keys_after)) = cnt) ” &&
  “ (ParallelPermutation groups keys groups_after keys_after) ” &&
  “ (PairCountPrefix groups keys cnt total) ”
  &&  (intArray.full grp cnt groups_after)
  ** (intArray.full key cnt keys_after)
) ∨
(
forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  TT && emp 
|--
  “ (PairCountPrefix groups keys cnt total) ”
  &&  emp
)

noncomputable def count_pairs_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (total : Int) ,
forall (PreH1 : (i >= cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= cnt)) (PreH9 : ((0 : Int) <= total)) (PreH10 : (total <= 45000000000)) (PreH11 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH12 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH13 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH14 : (ValueRunBoundary groups_sorted i)) ,
  (PairCountPrefix groups keys cnt total)

noncomputable def count_pairs_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) ,
forall (PreH1 : ((0 : Int) <= cnt)) (PreH2 : (cnt <= cap)) (PreH3 : (cap <= 300000)) (PreH4 : (((@Zlength Int) (groups)) = cnt)) (PreH5 : (((@Zlength Int) (keys)) = cnt)) ,
  (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)
|--
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups)) = cnt) ” &&
  “ (((@Zlength Int) (keys)) = cnt) ”
  &&  (intArray.full grp cnt groups)
  ** (intArray.full key cnt keys)

noncomputable def count_pairs_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j < cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (j < cnt) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= j) ” &&
  “ (j <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (PairCountPrefix groups_sorted keys_sorted i total) ” &&
  “ (ValueRunBoundary groups_sorted i) ” &&
  “ (SameValueRange groups_sorted i j) ”
  &&  (((grp + (j * sizeof(INT)))) # Int |-> ((Znth j groups_sorted (0 : Int))))
  ** (intArray.missing_i grp j (0 : Int) cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)

noncomputable def count_pairs_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (total : Int) ,
forall (PreH1 : (j < cnt)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < cnt)) (PreH9 : (i <= j)) (PreH10 : (j <= cnt)) (PreH11 : ((0 : Int) <= total)) (PreH12 : (total <= 45000000000)) (PreH13 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH14 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH15 : (PairCountPrefix groups_sorted keys_sorted i total)) (PreH16 : (ValueRunBoundary groups_sorted i)) (PreH17 : (SameValueRange groups_sorted i j)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (j < cnt) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < cnt) ” &&
  “ (i <= j) ” &&
  “ (j <= cnt) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (PairCountPrefix groups_sorted keys_sorted i total) ” &&
  “ (ValueRunBoundary groups_sorted i) ” &&
  “ (SameValueRange groups_sorted i j) ”
  &&  (((grp + (i * sizeof(INT)))) # Int |-> ((Znth i groups_sorted (0 : Int))))
  ** (intArray.missing_i grp i (0 : Int) cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)

noncomputable def count_pairs_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q < j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH25 : (ValueRunBoundary groups_sorted i)) (PreH26 : (ValueRunBoundary groups_sorted j)) (PreH27 : (SameValueRange groups_sorted i j)) (PreH28 : (SameValueRange keys_sorted p q)) (PreH29 : (RangeRunBoundary keys_sorted i j p)) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full grp cnt groups_sorted)
  ** (intArray.full key cnt keys_sorted)
|--
  “ (q < j) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= p) ” &&
  “ (p < j) ” &&
  “ (p <= q) ” &&
  “ (q <= j) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < cnt) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= cnt) ” &&
  “ (q < j) ” &&
  “ (q < cnt) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (ValueRunBoundary groups_sorted i) ” &&
  “ (ValueRunBoundary groups_sorted j) ” &&
  “ (SameValueRange groups_sorted i j) ” &&
  “ (SameValueRange keys_sorted p q) ” &&
  “ (RangeRunBoundary keys_sorted i j p) ” &&
  “ (CountGroupPhase groups_sorted keys_sorted i j p total) ”
  &&  (((key + (q * sizeof(INT)))) # Int |-> ((Znth q keys_sorted (0 : Int))))
  ** (intArray.missing_i key q (0 : Int) cnt keys_sorted)
  ** (intArray.full grp cnt groups_sorted)

noncomputable def count_pairs_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (groups : (List Int)) (keys : (List Int)) (cap : Int) (grp : Int) (key : Int) (cnt : Int) (groups_sorted : (List Int)) (keys_sorted : (List Int)) (i : Int) (j : Int) (p : Int) (q : Int) (g : Int) (total : Int) ,
forall (PreH1 : (q < j)) (PreH2 : ((0 : Int) <= cnt)) (PreH3 : (cnt <= cap)) (PreH4 : (cap <= 300000)) (PreH5 : (((@Zlength Int) (groups_sorted)) = cnt)) (PreH6 : (((@Zlength Int) (keys_sorted)) = cnt)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= cnt)) (PreH10 : (i <= p)) (PreH11 : (p < j)) (PreH12 : (p <= q)) (PreH13 : (q <= j)) (PreH14 : ((0 : Int) <= p)) (PreH15 : (p < cnt)) (PreH16 : ((0 : Int) <= q)) (PreH17 : (q <= cnt)) (PreH18 : (q < j)) (PreH19 : (q < cnt)) (PreH20 : (g = (j - i))) (PreH21 : ((0 : Int) <= total)) (PreH22 : (total <= 45000000000)) (PreH23 : (ParallelPermutation groups keys groups_sorted keys_sorted)) (PreH24 : (ItemsIncreasing groups_sorted keys_sorted)) (PreH25 : (ValueRunBoundary groups_sorted i)) (PreH26 : (ValueRunBoundary groups_sorted j)) (PreH27 : (SameValueRange groups_sorted i j)) (PreH28 : (SameValueRange keys_sorted p q)) (PreH29 : (RangeRunBoundary keys_sorted i j p)) (PreH30 : (CountGroupPhase groups_sorted keys_sorted i j p total)) ,
  (intArray.full key cnt keys_sorted)
  ** (intArray.full grp cnt groups_sorted)
|--
  “ (q < j) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= cap) ” &&
  “ (cap <= 300000) ” &&
  “ (((@Zlength Int) (groups_sorted)) = cnt) ” &&
  “ (((@Zlength Int) (keys_sorted)) = cnt) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= cnt) ” &&
  “ (i <= p) ” &&
  “ (p < j) ” &&
  “ (p <= q) ” &&
  “ (q <= j) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < cnt) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (q <= cnt) ” &&
  “ (q < j) ” &&
  “ (q < cnt) ” &&
  “ (g = (j - i)) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 45000000000) ” &&
  “ (ParallelPermutation groups keys groups_sorted keys_sorted) ” &&
  “ (ItemsIncreasing groups_sorted keys_sorted) ” &&
  “ (ValueRunBoundary groups_sorted i) ” &&
  “ (ValueRunBoundary groups_sorted j) ” &&
  “ (SameValueRange groups_sorted i j) ” &&
  “ (SameValueRange keys_sorted p q) ” &&
  “ (RangeRunBoundary keys_sorted i j p) ” &&
  “ (CountGroupPhase groups_sorted keys_sorted i j p total) ”
  &&  (((key + (p * sizeof(INT)))) # Int |-> ((Znth p keys_sorted (0 : Int))))
  ** (intArray.missing_i key p (0 : Int) cnt keys_sorted)
  ** (intArray.full grp cnt groups_sorted)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default))))))) ,
  ((( &( "nh" ) )) # Int |->_)
  ** ((( &( "nv" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default))))))) ,
  ((( &( "nv" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default))))))) ,
  ((( &( "p" ) )) # Int |->_)
  ** ((( &( "nh" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nv" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH2 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH3 : (p < k)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (2 <= m)) (PreH7 : (m <= 200000)) (PreH8 : (2 <= k)) (PreH9 : (k <= 300000)) (PreH10 : (n = ((@Zlength Int) (x_lines)))) (PreH11 : (m = ((@Zlength Int) (y_lines)))) (PreH12 : (k = ((@Zlength (Int × Int)) (people)))) (PreH13 : (((@Zlength Int) (person_x)) = k)) (PreH14 : (((@Zlength Int) (person_y)) = k)) (PreH15 : (Pre x_lines y_lines people)) (PreH16 : (StreetCoordinateBounds x_lines)) (PreH17 : (StreetCoordinateBounds y_lines)) (PreH18 : (PeopleCoordinateBounds people)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH20 : ((0 : Int) <= p)) (PreH21 : (p <= k)) (PreH22 : ((0 : Int) <= nv)) (PreH23 : (nv <= p)) (PreH24 : ((0 : Int) <= nh)) (PreH25 : (nh <= p)) (PreH26 : (((@Zlength Int) (vg)) = nv)) (PreH27 : (((@Zlength Int) (vk)) = nv)) (PreH28 : (((@Zlength Int) (hg)) = nh)) (PreH29 : (((@Zlength Int) (hk)) = nh)) (PreH30 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH33 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH34 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH35 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg va_key nv k ((@replace_Znth Int) ((nv - nv)) ((Znth p person_x (0 : Int))) (vk_tail)))
  ** (intArray.full px k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((nv + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nv + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg va_key nv k ((@replace_Znth Int) ((nv - nv)) ((Znth p person_x (0 : Int))) (vk_tail)))
  ** (intArray.full px k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval < (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg ha_key nh k ((@replace_Znth Int) ((nh - nh)) ((Znth p person_y (0 : Int))) (hk_tail)))
  ** (intArray.full py k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
|--
  “ ((nh + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (nh + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg ha_key nh k ((@replace_Znth Int) ((nh - nh)) ((Znth p person_y (0 : Int))) (hk_tail)))
  ** (intArray.full py k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |-> (retval_2))
  ** (intArray.full ys m y_lines)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : ((0 : Int) <= sy)) (PreH36 : (vg_next = (vg ++ (sy :: (@List.nil Int))))) (PreH37 : (vk_next = (vk ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : ((0 : Int) <= sy)) (PreH36 : (vg_next = (vg ++ (sy :: (@List.nil Int))))) (PreH37 : (vk_next = (vk ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : ((0 : Int) <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = (hg ++ (sx :: (@List.nil Int))))) (PreH40 : (hk_next = (hk ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : ((0 : Int) <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = (hg ++ (sx :: (@List.nil Int))))) (PreH40 : (hk_next = (hk ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : (sx < (0 : Int))) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : (sx < (0 : Int))) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((retval + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + retval_2)) ”
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((retval + retval_2) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval + retval_2)) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((retval + retval_2) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((-9223372036854775808) <= (retval + retval_2)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default))))))) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
|--
  EX vg : (List Int), EX vk : (List Int), EX hg : (List Int), EX hk : (List Int), EX vg_tail : (List Int), EX vk_tail : (List Int), EX hg_tail : (List Int), EX hk_tail : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength Int) (vg)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (vk)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (hg)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (hk)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - (0 : Int))) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (0 : Int) vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (0 : Int) vg vk hg hk) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp (0 : Int) vg)
  ** (intArray.seg va_grp (0 : Int) k vg_tail)
  ** (intArray.full va_key (0 : Int) vk)
  ** (intArray.seg va_key (0 : Int) k vk_tail)
  ** (intArray.full ha_grp (0 : Int) hg)
  ** (intArray.seg ha_grp (0 : Int) k hg_tail)
  ** (intArray.full ha_key (0 : Int) hk)
  ** (intArray.seg ha_key (0 : Int) k hk_tail)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) <= (Znth i x_lines (0 : Int))) ∧ ((Znth i x_lines (0 : Int)) <= 1000000)))) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (((0 : Int) <= (Znth i y_lines (0 : Int))) ∧ ((Znth i y_lines (0 : Int)) <= 1000000)))) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((((0 : Int) <= ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ (((@Prod.fst Int Int) ((Znth i people __default))) <= 1000000)) ∧ ((0 : Int) <= ((@Prod.snd Int Int) ((Znth i people __default))))) ∧ (((@Prod.snd Int Int) ((Znth i people __default))) <= 1000000)))) (PreH10 : (Pre x_lines y_lines people)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < k)) -> (((Znth i person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth i people __default)))) ∧ ((Znth i person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth i people __default))))))) ,
  (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
|--
  EX vg_tail : (List Int), EX vk_tail : (List Int), EX hg_tail : (List Int), EX hk_tail : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - (0 : Int))) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - (0 : Int))) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) (@List.nil Int)) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (0 : Int) (@List.nil Int) (@List.nil Int) (@List.nil Int) (@List.nil Int)) ”
  &&  (intArray.seg va_grp (0 : Int) k vg_tail)
  ** (intArray.seg va_key (0 : Int) k vk_tail)
  ** (intArray.seg ha_grp (0 : Int) k hg_tail)
  ** (intArray.seg ha_key (0 : Int) k hk_tail)
)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg va_key nv k ((@replace_Znth Int) ((nv - nv)) ((Znth p person_x (0 : Int))) (vk_tail)))
  ** (intArray.full px k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= (nv + 1)) ” &&
  “ ((nv + 1) <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = (nv + 1)) ” &&
  “ (((@Zlength Int) (vk_next)) = (nv + 1)) ” &&
  “ (((@Zlength Int) (hg_next)) = nh) ” &&
  “ (((@Zlength Int) (hk_next)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (vg_next = (vg_2 ++ (retval :: (@List.nil Int)))) ” &&
  “ (vk_next = (vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (hg_next = hg_2) ” &&
  “ (hk_next = hk_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp (nv + 1) vg_next)
  ** (intArray.seg va_grp (nv + 1) k vg_tail_2)
  ** (intArray.full va_key (nv + 1) vk_next)
  ** (intArray.seg va_key (nv + 1) k vk_tail_2)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail_2)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (va_grp : Int) (va_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg va_key nv k ((@replace_Znth Int) ((nv - nv)) ((Znth p person_x (0 : Int))) (vk_tail)))
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= (nv + 1)) ” &&
  “ ((nv + 1) <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) ((vg_2 ++ (retval :: (@List.nil Int))))) = (nv + 1)) ” &&
  “ (((@Zlength Int) ((vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))))) = (nv + 1)) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - (nv + 1))) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg hk) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) (vg_2 ++ (retval :: (@List.nil Int))) (vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))) hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) (vg_2 ++ (retval :: (@List.nil Int))) (vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))) hg hk) ”
  &&  (intArray.full va_grp (nv + 1) (vg_2 ++ (retval :: (@List.nil Int))))
  ** (intArray.seg va_grp (nv + 1) k vg_tail_2)
  ** (intArray.full va_key (nv + 1) (vk_2 ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg va_key (nv + 1) k vk_tail_2)
)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg ha_key nh k ((@replace_Znth Int) ((nh - nh)) ((Znth p person_y (0 : Int))) (hk_tail)))
  ** (intArray.full py k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= (nh + 1)) ” &&
  “ ((nh + 1) <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = nv) ” &&
  “ (((@Zlength Int) (vk_next)) = nv) ” &&
  “ (((@Zlength Int) (hg_next)) = (nh + 1)) ” &&
  “ (((@Zlength Int) (hk_next)) = (nh + 1)) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - (nh + 1))) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - (nh + 1))) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (retval < (0 : Int)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (vg_next = vg_2) ” &&
  “ (vk_next = vk_2) ” &&
  “ (hg_next = (hg_2 ++ (retval_2 :: (@List.nil Int)))) ” &&
  “ (hk_next = (hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp (nh + 1) hg_next)
  ** (intArray.seg ha_grp (nh + 1) k hg_tail_2)
  ** (intArray.full ha_key (nh + 1) hk_next)
  ** (intArray.seg ha_key (nh + 1) k hk_tail_2)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg ha_key nh k ((@replace_Znth Int) ((nh - nh)) ((Znth p person_y (0 : Int))) (hk_tail)))
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
|--
  EX hg_2 : (List Int), EX hk_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= (nh + 1)) ” &&
  “ ((nh + 1) <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) ((hg_2 ++ (retval_2 :: (@List.nil Int))))) = (nh + 1)) ” &&
  “ (((@Zlength Int) ((hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int))))) = (nh + 1)) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - (nh + 1))) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - (nh + 1))) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg_2 hk_2) ” &&
  “ (retval < (0 : Int)) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg vk (hg_2 ++ (retval_2 :: (@List.nil Int))) (hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int)))) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg vk (hg_2 ++ (retval_2 :: (@List.nil Int))) (hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int)))) ”
  &&  (intArray.full ha_grp (nh + 1) (hg_2 ++ (retval_2 :: (@List.nil Int))))
  ** (intArray.seg ha_grp (nh + 1) k hg_tail_2)
  ** (intArray.full ha_key (nh + 1) (hk_2 ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int))))
  ** (intArray.seg ha_key (nh + 1) k hk_tail_2)
)

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_next : (List Int), EX vk_next : (List Int), EX hg_next : (List Int), EX hk_next : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p < k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_next)) = nv) ” &&
  “ (((@Zlength Int) (vk_next)) = nv) ” &&
  “ (((@Zlength Int) (hg_next)) = nh) ” &&
  “ (((@Zlength Int) (hk_next)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg_2 vk_2 hg_2 hk_2) ” &&
  “ (retval < (0 : Int)) ” &&
  “ (retval_2 < (0 : Int)) ” &&
  “ (vg_next = vg_2) ” &&
  “ (vk_next = vk_2) ” &&
  “ (hg_next = hg_2) ” &&
  “ (hk_next = hk_2) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail_2)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  TT && emp 
|--
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg vk hg hk) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg vk hg hk) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg vk hg hk)

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 < (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (ClassifiedPrefix x_lines y_lines people (p + 1) vg vk hg hk)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : ((0 : Int) <= sy)) (PreH36 : (vg_next = (vg ++ (sy :: (@List.nil Int))))) (PreH37 : (vk_next = (vk ++ ((Znth p person_x (0 : Int)) :: (@List.nil Int))))) (PreH38 : (hg_next = hg)) (PreH39 : (hk_next = hk)) (PreH40 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH41 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_2)) = nv) ” &&
  “ (((@Zlength Int) (vk_2)) = nv) ” &&
  “ (((@Zlength Int) (hg_2)) = nh) ” &&
  “ (((@Zlength Int) (hk_2)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_2)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_2)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp nh hg_2)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_2)
  ** (intArray.seg ha_key nh k hk_tail_2)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : ((0 : Int) <= sx)) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = (hg ++ (sx :: (@List.nil Int))))) (PreH40 : (hk_next = (hk ++ ((Znth p person_y (0 : Int)) :: (@List.nil Int))))) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_2)) = nv) ” &&
  “ (((@Zlength Int) (vk_2)) = nv) ” &&
  “ (((@Zlength Int) (hg_2)) = nh) ” &&
  “ (((@Zlength Int) (hk_2)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_2)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_2)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp nh hg_2)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_2)
  ** (intArray.seg ha_key nh k hk_tail_2)

noncomputable def solver_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_next : (List Int)) (vk_next : (List Int)) (hg_next : (List Int)) (hk_next : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (sy : Int) (sx : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : ((0 : Int) <= p)) (PreH18 : (p < k)) (PreH19 : ((0 : Int) <= nv)) (PreH20 : (nv <= (p + 1))) (PreH21 : ((0 : Int) <= nh)) (PreH22 : (nh <= (p + 1))) (PreH23 : (((@Zlength Int) (vg_next)) = nv)) (PreH24 : (((@Zlength Int) (vk_next)) = nv)) (PreH25 : (((@Zlength Int) (hg_next)) = nh)) (PreH26 : (((@Zlength Int) (hk_next)) = nh)) (PreH27 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH28 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH30 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH31 : (StripIndex y_lines (Znth p person_y (0 : Int)) sy)) (PreH32 : (StripIndex x_lines (Znth p person_x (0 : Int)) sx)) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) (PreH35 : (sy < (0 : Int))) (PreH36 : (sx < (0 : Int))) (PreH37 : (vg_next = vg)) (PreH38 : (vk_next = vk)) (PreH39 : (hg_next = hg)) (PreH40 : (hk_next = hk)) (PreH41 : (ClassifiedPrefix x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) (PreH42 : (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_next vk_next hg_next hk_next)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_next)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk_next)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg_next)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk_next)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= (p + 1)) ” &&
  “ ((p + 1) <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= (p + 1)) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= (p + 1)) ” &&
  “ (((@Zlength Int) (vg_2)) = nv) ” &&
  “ (((@Zlength Int) (vk_2)) = nv) ” &&
  “ (((@Zlength Int) (hg_2)) = nh) ” &&
  “ (((@Zlength Int) (hk_2)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people (p + 1) vg_2 vk_2 hg_2 hk_2) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_2)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_2)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp nh hg_2)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_2)
  ** (intArray.seg ha_key nh k hk_tail_2)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  EX vg_2 : (List Int), EX vk_2 : (List Int), EX hg_2 : (List Int), EX hk_2 : (List Int), EX vg_tail_2 : (List Int), EX vk_tail_2 : (List Int), EX hg_tail_2 : (List Int), EX hk_tail_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ (((@Zlength Int) (vg_2)) = nv) ” &&
  “ (((@Zlength Int) (vk_2)) = nv) ” &&
  “ (((@Zlength Int) (hg_2)) = nh) ” &&
  “ (((@Zlength Int) (hk_2)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail_2)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail_2)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail_2)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people k vg_2 vk_2 hg_2 hk_2) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg_2 vk_2 hg_2 hk_2) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg_2)
  ** (intArray.seg va_grp nv k vg_tail_2)
  ** (intArray.full va_key nv vk_2)
  ** (intArray.seg va_key nv k vk_tail_2)
  ** (intArray.full ha_grp nh hg_2)
  ** (intArray.seg ha_grp nh k hg_tail_2)
  ** (intArray.full ha_key nh hk_2)
  ** (intArray.seg ha_key nh k hk_tail_2)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  TT && emp 
|--
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk) ” &&
  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p >= k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (Spec x_lines y_lines people (retval + retval_2)) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (Spec x_lines y_lines people (retval + retval_2)) ”
  &&  (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (Spec x_lines y_lines people (retval + retval_2)) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (n : Int) (m : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) (retval_2 : Int) (groups_after_2 : (List Int)) (keys_after_2 : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after_2)) = nh)) (PreH2 : (((@Zlength Int) (keys_after_2)) = nh)) (PreH3 : (ParallelPermutation hg hk groups_after_2 keys_after_2)) (PreH4 : (PairCountPrefix hg hk nh retval_2)) (PreH5 : (((@Zlength Int) (groups_after)) = nv)) (PreH6 : (((@Zlength Int) (keys_after)) = nv)) (PreH7 : (ParallelPermutation vg vk groups_after keys_after)) (PreH8 : (PairCountPrefix vg vk nv retval)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (2 <= m)) (PreH12 : (m <= 200000)) (PreH13 : (2 <= k)) (PreH14 : (k <= 300000)) (PreH15 : (n = ((@Zlength Int) (x_lines)))) (PreH16 : (m = ((@Zlength Int) (y_lines)))) (PreH17 : (k = ((@Zlength (Int × Int)) (people)))) (PreH18 : (((@Zlength Int) (person_x)) = k)) (PreH19 : (((@Zlength Int) (person_y)) = k)) (PreH20 : (Pre x_lines y_lines people)) (PreH21 : (StreetCoordinateBounds x_lines)) (PreH22 : (StreetCoordinateBounds y_lines)) (PreH23 : (PeopleCoordinateBounds people)) (PreH24 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full ha_grp nh groups_after_2)
  ** (intArray.full ha_key nh keys_after_2)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  (intArray.full_shape va_grp k)
  ** (intArray.full_shape va_key k)
  ** (intArray.full_shape ha_grp k)
  ** (intArray.full_shape ha_key k)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((py + (p * sizeof(INT)))) # Int |-> ((Znth p person_y (0 : Int))))
  ** (intArray.missing_i py p (0 : Int) k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_2_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_y (0 : Int)) <= 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_y (0 : Int))) ” &&
  “ ((Znth (m - 1) y_lines (0 : Int)) = 1000000) ” &&
  “ ((Znth (0 : Int) y_lines (0 : Int)) = (0 : Int)) ” &&
  “ ( AUXLib.mono_inc  y_lines) ”
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ( AUXLib.mono_inc  y_lines) ” &&
  “ ((Znth (0 : Int) y_lines (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (m - 1) y_lines (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_y (0 : Int))) ” &&
  “ ((Znth p person_y (0 : Int)) <= 1000000) ”
)

noncomputable def solver_partial_solve_wit_2_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ( AUXLib.mono_inc  y_lines) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth (0 : Int) y_lines (0 : Int)) = (0 : Int)) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth (m - 1) y_lines (0 : Int)) = 1000000) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= (Znth p person_y (0 : Int))) ”

noncomputable def solver_partial_solve_wit_2_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (nh >= INT_MIN)) (PreH8 : (nv >= INT_MIN)) (PreH9 : (p >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (p < k)) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (2 <= m)) (PreH17 : (m <= 200000)) (PreH18 : (2 <= k)) (PreH19 : (k <= 300000)) (PreH20 : (n = ((@Zlength Int) (x_lines)))) (PreH21 : (m = ((@Zlength Int) (y_lines)))) (PreH22 : (k = ((@Zlength (Int × Int)) (people)))) (PreH23 : (((@Zlength Int) (person_x)) = k)) (PreH24 : (((@Zlength Int) (person_y)) = k)) (PreH25 : (Pre x_lines y_lines people)) (PreH26 : (StreetCoordinateBounds x_lines)) (PreH27 : (StreetCoordinateBounds y_lines)) (PreH28 : (PeopleCoordinateBounds people)) (PreH29 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH30 : ((0 : Int) <= p)) (PreH31 : (p <= k)) (PreH32 : ((0 : Int) <= nv)) (PreH33 : (nv <= p)) (PreH34 : ((0 : Int) <= nh)) (PreH35 : (nh <= p)) (PreH36 : (((@Zlength Int) (vg)) = nv)) (PreH37 : (((@Zlength Int) (vk)) = nv)) (PreH38 : (((@Zlength Int) (hg)) = nh)) (PreH39 : (((@Zlength Int) (hk)) = nh)) (PreH40 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH41 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH42 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH43 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH44 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH45 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |->_)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_y (0 : Int)) <= 1000000) ”

noncomputable def solver_partial_solve_wit_2_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (p < k)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (2 <= m)) (PreH5 : (m <= 200000)) (PreH6 : (2 <= k)) (PreH7 : (k <= 300000)) (PreH8 : (n = ((@Zlength Int) (x_lines)))) (PreH9 : (m = ((@Zlength Int) (y_lines)))) (PreH10 : (k = ((@Zlength (Int × Int)) (people)))) (PreH11 : (((@Zlength Int) (person_x)) = k)) (PreH12 : (((@Zlength Int) (person_y)) = k)) (PreH13 : (Pre x_lines y_lines people)) (PreH14 : (StreetCoordinateBounds x_lines)) (PreH15 : (StreetCoordinateBounds y_lines)) (PreH16 : (PeopleCoordinateBounds people)) (PreH17 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH18 : ((0 : Int) <= p)) (PreH19 : (p <= k)) (PreH20 : ((0 : Int) <= nv)) (PreH21 : (nv <= p)) (PreH22 : ((0 : Int) <= nh)) (PreH23 : (nh <= p)) (PreH24 : (((@Zlength Int) (vg)) = nv)) (PreH25 : (((@Zlength Int) (vk)) = nv)) (PreH26 : (((@Zlength Int) (hg)) = nh)) (PreH27 : (((@Zlength Int) (hk)) = nh)) (PreH28 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH29 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH31 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH32 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH33 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (((@Zlength Int) (y_lines)) = m) ” &&
  “ ( AUXLib.mono_inc  y_lines) ” &&
  “ ((Znth (0 : Int) y_lines (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (m - 1) y_lines (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_y (0 : Int))) ” &&
  “ ((Znth p person_y (0 : Int)) <= 1000000) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_2_pure (programVariables := programVariables) -> solver_partial_solve_wit_2_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (x_lines)))) (PreH10 : (m = ((@Zlength Int) (y_lines)))) (PreH11 : (k = ((@Zlength (Int × Int)) (people)))) (PreH12 : (((@Zlength Int) (person_x)) = k)) (PreH13 : (((@Zlength Int) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people)) (PreH15 : (StreetCoordinateBounds x_lines)) (PreH16 : (StreetCoordinateBounds y_lines)) (PreH17 : (PeopleCoordinateBounds people)) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH19 : ((0 : Int) <= p)) (PreH20 : (p <= k)) (PreH21 : ((0 : Int) <= nv)) (PreH22 : (nv <= p)) (PreH23 : ((0 : Int) <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((px + (p * sizeof(INT)))) # Int |-> ((Znth p person_x (0 : Int))))
  ** (intArray.missing_i px p (0 : Int) k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (x_lines)))) (PreH10 : (m = ((@Zlength Int) (y_lines)))) (PreH11 : (k = ((@Zlength (Int × Int)) (people)))) (PreH12 : (((@Zlength Int) (person_x)) = k)) (PreH13 : (((@Zlength Int) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people)) (PreH15 : (StreetCoordinateBounds x_lines)) (PreH16 : (StreetCoordinateBounds y_lines)) (PreH17 : (PeopleCoordinateBounds people)) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH19 : ((0 : Int) <= p)) (PreH20 : (p <= k)) (PreH21 : ((0 : Int) <= nv)) (PreH22 : (nv <= p)) (PreH23 : ((0 : Int) <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_x (0 : Int)) <= 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_x (0 : Int))) ” &&
  “ ((Znth (n - 1) x_lines (0 : Int)) = 1000000) ” &&
  “ ((Znth (0 : Int) x_lines (0 : Int)) = (0 : Int)) ” &&
  “ ( AUXLib.mono_inc  x_lines) ”
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ( AUXLib.mono_inc  x_lines) ” &&
  “ ((Znth (0 : Int) x_lines (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) x_lines (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_x (0 : Int))) ” &&
  “ ((Znth p person_x (0 : Int)) <= 1000000) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ( AUXLib.mono_inc  x_lines) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth (0 : Int) x_lines (0 : Int)) = (0 : Int)) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth (n - 1) x_lines (0 : Int)) = 1000000) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= (Znth p person_x (0 : Int))) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (p <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (retval <= INT_MAX)) (PreH8 : (nh >= INT_MIN)) (PreH9 : (nv >= INT_MIN)) (PreH10 : (p >= INT_MIN)) (PreH11 : (k >= INT_MIN)) (PreH12 : (m >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (retval >= INT_MIN)) (PreH15 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH16 : (p < k)) (PreH17 : (2 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (2 <= m)) (PreH20 : (m <= 200000)) (PreH21 : (2 <= k)) (PreH22 : (k <= 300000)) (PreH23 : (n = ((@Zlength Int) (x_lines)))) (PreH24 : (m = ((@Zlength Int) (y_lines)))) (PreH25 : (k = ((@Zlength (Int × Int)) (people)))) (PreH26 : (((@Zlength Int) (person_x)) = k)) (PreH27 : (((@Zlength Int) (person_y)) = k)) (PreH28 : (Pre x_lines y_lines people)) (PreH29 : (StreetCoordinateBounds x_lines)) (PreH30 : (StreetCoordinateBounds y_lines)) (PreH31 : (PeopleCoordinateBounds people)) (PreH32 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH33 : ((0 : Int) <= p)) (PreH34 : (p <= k)) (PreH35 : ((0 : Int) <= nv)) (PreH36 : (nv <= p)) (PreH37 : ((0 : Int) <= nh)) (PreH38 : (nh <= p)) (PreH39 : (((@Zlength Int) (vg)) = nv)) (PreH40 : (((@Zlength Int) (vk)) = nv)) (PreH41 : (((@Zlength Int) (hg)) = nh)) (PreH42 : (((@Zlength Int) (hk)) = nh)) (PreH43 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH44 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH45 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH46 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH47 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH48 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** ((( &( "sx" ) )) # Int |->_)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** ((( &( "sy" ) )) # Int |-> (retval))
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((Znth p person_x (0 : Int)) <= 1000000) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH2 : (p < k)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (2 <= m)) (PreH6 : (m <= 200000)) (PreH7 : (2 <= k)) (PreH8 : (k <= 300000)) (PreH9 : (n = ((@Zlength Int) (x_lines)))) (PreH10 : (m = ((@Zlength Int) (y_lines)))) (PreH11 : (k = ((@Zlength (Int × Int)) (people)))) (PreH12 : (((@Zlength Int) (person_x)) = k)) (PreH13 : (((@Zlength Int) (person_y)) = k)) (PreH14 : (Pre x_lines y_lines people)) (PreH15 : (StreetCoordinateBounds x_lines)) (PreH16 : (StreetCoordinateBounds y_lines)) (PreH17 : (PeopleCoordinateBounds people)) (PreH18 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH19 : ((0 : Int) <= p)) (PreH20 : (p <= k)) (PreH21 : ((0 : Int) <= nv)) (PreH22 : (nv <= p)) (PreH23 : ((0 : Int) <= nh)) (PreH24 : (nh <= p)) (PreH25 : (((@Zlength Int) (vg)) = nv)) (PreH26 : (((@Zlength Int) (vk)) = nv)) (PreH27 : (((@Zlength Int) (hg)) = nh)) (PreH28 : (((@Zlength Int) (hk)) = nh)) (PreH29 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH30 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH31 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH32 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH33 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH34 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full xs n x_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (x_lines)) = n) ” &&
  “ ( AUXLib.mono_inc  x_lines) ” &&
  “ ((Znth (0 : Int) x_lines (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n - 1) x_lines (0 : Int)) = 1000000) ” &&
  “ ((0 : Int) <= (Znth p person_x (0 : Int))) ” &&
  “ ((Znth p person_x (0 : Int)) <= 1000000) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval >= (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((va_grp + (nv * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i va_grp nv nv k vg_tail)
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval >= (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((px + (p * sizeof(INT)))) # Int |-> ((Znth p person_x (0 : Int))))
  ** (intArray.missing_i px p (0 : Int) k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval >= (0 : Int))) (PreH2 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH3 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH4 : (p < k)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : ((0 : Int) <= p)) (PreH22 : (p <= k)) (PreH23 : ((0 : Int) <= nv)) (PreH24 : (nv <= p)) (PreH25 : ((0 : Int) <= nh)) (PreH26 : (nh <= p)) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full px k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval >= (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((va_key + (nv * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i va_key nv nv k vk_tail)
  ** (intArray.full px k person_x)
  ** (intArray.seg va_grp nv k ((@replace_Znth Int) ((nv - nv)) (retval) (vg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval < (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((ha_grp + (nh * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ha_grp nh nh k hg_tail)
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval < (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((py + (p * sizeof(INT)))) # Int |-> ((Znth p person_y (0 : Int))))
  ** (intArray.missing_i py p (0 : Int) k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (p : Int) (nv : Int) (nh : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (retval_2 >= (0 : Int))) (PreH2 : (retval < (0 : Int))) (PreH3 : (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2)) (PreH4 : (StripIndex y_lines (Znth p person_y (0 : Int)) retval)) (PreH5 : (p < k)) (PreH6 : (2 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (2 <= m)) (PreH9 : (m <= 200000)) (PreH10 : (2 <= k)) (PreH11 : (k <= 300000)) (PreH12 : (n = ((@Zlength Int) (x_lines)))) (PreH13 : (m = ((@Zlength Int) (y_lines)))) (PreH14 : (k = ((@Zlength (Int × Int)) (people)))) (PreH15 : (((@Zlength Int) (person_x)) = k)) (PreH16 : (((@Zlength Int) (person_y)) = k)) (PreH17 : (Pre x_lines y_lines people)) (PreH18 : (StreetCoordinateBounds x_lines)) (PreH19 : (StreetCoordinateBounds y_lines)) (PreH20 : (PeopleCoordinateBounds people)) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH22 : ((0 : Int) <= p)) (PreH23 : (p <= k)) (PreH24 : ((0 : Int) <= nv)) (PreH25 : (nv <= p)) (PreH26 : ((0 : Int) <= nh)) (PreH27 : (nh <= p)) (PreH28 : (((@Zlength Int) (vg)) = nv)) (PreH29 : (((@Zlength Int) (vk)) = nv)) (PreH30 : (((@Zlength Int) (hg)) = nh)) (PreH31 : (((@Zlength Int) (hk)) = nh)) (PreH32 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH34 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH35 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH36 : (ClassifiedPrefix x_lines y_lines people p vg vk hg hk)) (PreH37 : (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk)) ,
  (intArray.full py k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (retval_2 >= (0 : Int)) ” &&
  “ (retval < (0 : Int)) ” &&
  “ (StripIndex x_lines (Znth p person_x (0 : Int)) retval_2) ” &&
  “ (StripIndex y_lines (Znth p person_y (0 : Int)) retval) ” &&
  “ (p < k) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= k) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= p) ” &&
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= p) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people p vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people p vg vk hg hk) ”
  &&  (((ha_key + (nh * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ha_key nh nh k hk_tail)
  ** (intArray.full py k person_y)
  ** (intArray.seg ha_grp nh k ((@replace_Znth Int) ((nh - nh)) (retval_2) (hg_tail)))
  ** (intArray.full xs n x_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full ys m y_lines)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)

noncomputable def solver_partial_solve_wit_11_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : (((@Zlength Int) (vg)) = nv)) (PreH18 : (((@Zlength Int) (vk)) = nv)) (PreH19 : (((@Zlength Int) (hg)) = nh)) (PreH20 : (((@Zlength Int) (hk)) = nh)) (PreH21 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH22 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH23 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH24 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH25 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH26 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (nv <= k) ” &&
  “ ((0 : Int) <= nv) ”
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Int) (x_lines)))) (PreH18 : (m = ((@Zlength Int) (y_lines)))) (PreH19 : (k = ((@Zlength (Int × Int)) (people)))) (PreH20 : (((@Zlength Int) (person_x)) = k)) (PreH21 : (((@Zlength Int) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people)) (PreH23 : (StreetCoordinateBounds x_lines)) (PreH24 : (StreetCoordinateBounds y_lines)) (PreH25 : (PeopleCoordinateBounds people)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= k) ”
)

noncomputable def solver_partial_solve_wit_11_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Int) (x_lines)))) (PreH18 : (m = ((@Zlength Int) (y_lines)))) (PreH19 : (k = ((@Zlength (Int × Int)) (people)))) (PreH20 : (((@Zlength Int) (person_x)) = k)) (PreH21 : (((@Zlength Int) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people)) (PreH23 : (StreetCoordinateBounds x_lines)) (PreH24 : (StreetCoordinateBounds y_lines)) (PreH25 : (PeopleCoordinateBounds people)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nv) ”

noncomputable def solver_partial_solve_wit_11_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (2 <= n)) (PreH12 : (n <= 200000)) (PreH13 : (2 <= m)) (PreH14 : (m <= 200000)) (PreH15 : (2 <= k)) (PreH16 : (k <= 300000)) (PreH17 : (n = ((@Zlength Int) (x_lines)))) (PreH18 : (m = ((@Zlength Int) (y_lines)))) (PreH19 : (k = ((@Zlength (Int × Int)) (people)))) (PreH20 : (((@Zlength Int) (person_x)) = k)) (PreH21 : (((@Zlength Int) (person_y)) = k)) (PreH22 : (Pre x_lines y_lines people)) (PreH23 : (StreetCoordinateBounds x_lines)) (PreH24 : (StreetCoordinateBounds y_lines)) (PreH25 : (PeopleCoordinateBounds people)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH27 : (((@Zlength Int) (vg)) = nv)) (PreH28 : (((@Zlength Int) (vk)) = nv)) (PreH29 : (((@Zlength Int) (hg)) = nh)) (PreH30 : (((@Zlength Int) (hk)) = nh)) (PreH31 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH32 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH33 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH34 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH35 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH36 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (nv <= k) ”

noncomputable def solver_partial_solve_wit_11_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) ,
forall (__default : (Int × Int)),
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (2 <= m)) (PreH4 : (m <= 200000)) (PreH5 : (2 <= k)) (PreH6 : (k <= 300000)) (PreH7 : (n = ((@Zlength Int) (x_lines)))) (PreH8 : (m = ((@Zlength Int) (y_lines)))) (PreH9 : (k = ((@Zlength (Int × Int)) (people)))) (PreH10 : (((@Zlength Int) (person_x)) = k)) (PreH11 : (((@Zlength Int) (person_y)) = k)) (PreH12 : (Pre x_lines y_lines people)) (PreH13 : (StreetCoordinateBounds x_lines)) (PreH14 : (StreetCoordinateBounds y_lines)) (PreH15 : (PeopleCoordinateBounds people)) (PreH16 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH17 : (((@Zlength Int) (vg)) = nv)) (PreH18 : (((@Zlength Int) (vk)) = nv)) (PreH19 : (((@Zlength Int) (hg)) = nh)) (PreH20 : (((@Zlength Int) (hk)) = nh)) (PreH21 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH22 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH23 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH24 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH25 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH26 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.full va_grp nv vg)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.full va_key nv vk)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nv) ” &&
  “ (nv <= k) ” &&
  “ (k <= 300000) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk) ”
  &&  (intArray.full va_grp nv vg)
  ** (intArray.full va_key nv vk)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_11_pure (programVariables := programVariables) -> solver_partial_solve_wit_11_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_12_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after)) = nv)) (PreH2 : (((@Zlength Int) (keys_after)) = nv)) (PreH3 : (ParallelPermutation vg vk groups_after keys_after)) (PreH4 : (PairCountPrefix vg vk nv retval)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : (((@Zlength Int) (vg)) = nv)) (PreH22 : (((@Zlength Int) (vk)) = nv)) (PreH23 : (((@Zlength Int) (hg)) = nh)) (PreH24 : (((@Zlength Int) (hk)) = nh)) (PreH25 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH26 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH27 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH28 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH29 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH30 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (nh <= k) ” &&
  “ ((0 : Int) <= nh) ”
) ∨
(
forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Int) (groups_after)) = nv)) (PreH12 : (((@Zlength Int) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after)) (PreH14 : (PairCountPrefix vg vk nv retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Int) (x_lines)))) (PreH22 : (m = ((@Zlength Int) (y_lines)))) (PreH23 : (k = ((@Zlength (Int × Int)) (people)))) (PreH24 : (((@Zlength Int) (person_x)) = k)) (PreH25 : (((@Zlength Int) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people)) (PreH27 : (StreetCoordinateBounds x_lines)) (PreH28 : (StreetCoordinateBounds y_lines)) (PreH29 : (PeopleCoordinateBounds people)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH31 : (((@Zlength Int) (vg)) = nv)) (PreH32 : (((@Zlength Int) (vk)) = nv)) (PreH33 : (((@Zlength Int) (hg)) = nh)) (PreH34 : (((@Zlength Int) (hk)) = nh)) (PreH35 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH36 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH37 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH38 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= k) ”
)

noncomputable def solver_partial_solve_wit_12_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Int) (groups_after)) = nv)) (PreH12 : (((@Zlength Int) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after)) (PreH14 : (PairCountPrefix vg vk nv retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Int) (x_lines)))) (PreH22 : (m = ((@Zlength Int) (y_lines)))) (PreH23 : (k = ((@Zlength (Int × Int)) (people)))) (PreH24 : (((@Zlength Int) (person_x)) = k)) (PreH25 : (((@Zlength Int) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people)) (PreH27 : (StreetCoordinateBounds x_lines)) (PreH28 : (StreetCoordinateBounds y_lines)) (PreH29 : (PeopleCoordinateBounds people)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH31 : (((@Zlength Int) (vg)) = nv)) (PreH32 : (((@Zlength Int) (vk)) = nv)) (PreH33 : (((@Zlength Int) (hg)) = nh)) (PreH34 : (((@Zlength Int) (hk)) = nh)) (PreH35 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH36 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH37 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH38 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nh) ”

noncomputable def solver_partial_solve_wit_12_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (nh <= INT_MAX)) (PreH2 : (nv <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (nh >= INT_MIN)) (PreH7 : (nv >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (((@Zlength Int) (groups_after)) = nv)) (PreH12 : (((@Zlength Int) (keys_after)) = nv)) (PreH13 : (ParallelPermutation vg vk groups_after keys_after)) (PreH14 : (PairCountPrefix vg vk nv retval)) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (2 <= m)) (PreH18 : (m <= 200000)) (PreH19 : (2 <= k)) (PreH20 : (k <= 300000)) (PreH21 : (n = ((@Zlength Int) (x_lines)))) (PreH22 : (m = ((@Zlength Int) (y_lines)))) (PreH23 : (k = ((@Zlength (Int × Int)) (people)))) (PreH24 : (((@Zlength Int) (person_x)) = k)) (PreH25 : (((@Zlength Int) (person_y)) = k)) (PreH26 : (Pre x_lines y_lines people)) (PreH27 : (StreetCoordinateBounds x_lines)) (PreH28 : (StreetCoordinateBounds y_lines)) (PreH29 : (PeopleCoordinateBounds people)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH31 : (((@Zlength Int) (vg)) = nv)) (PreH32 : (((@Zlength Int) (vk)) = nv)) (PreH33 : (((@Zlength Int) (hg)) = nh)) (PreH34 : (((@Zlength Int) (hk)) = nh)) (PreH35 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH36 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH37 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH38 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH39 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH40 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** ((( &( "xs" ) )) # Ptr |-> (xs))
  ** ((( &( "ys" ) )) # Ptr |-> (ys))
  ** ((( &( "px" ) )) # Ptr |-> (px))
  ** ((( &( "py" ) )) # Ptr |-> (py))
  ** ((( &( "va_grp" ) )) # Ptr |-> (va_grp))
  ** ((( &( "va_key" ) )) # Ptr |-> (va_key))
  ** ((( &( "ha_grp" ) )) # Ptr |-> (ha_grp))
  ** ((( &( "ha_key" ) )) # Ptr |-> (ha_key))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "nv" ) )) # Int |-> (nv))
  ** ((( &( "nh" ) )) # Int |-> (nh))
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ (nh <= k) ”

noncomputable def solver_partial_solve_wit_12_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x_lines : (List Int)) (y_lines : (List Int)) (people : (List (Int × Int))) (person_x : (List Int)) (person_y : (List Int)) (xs : Int) (n : Int) (ys : Int) (m : Int) (px : Int) (py : Int) (k : Int) (va_grp : Int) (va_key : Int) (ha_grp : Int) (ha_key : Int) (vg : (List Int)) (vk : (List Int)) (hg : (List Int)) (hk : (List Int)) (vg_tail : (List Int)) (vk_tail : (List Int)) (hg_tail : (List Int)) (hk_tail : (List Int)) (nv : Int) (nh : Int) (retval : Int) (groups_after : (List Int)) (keys_after : (List Int)) ,
forall (__default : (Int × Int)),
forall (PreH1 : (((@Zlength Int) (groups_after)) = nv)) (PreH2 : (((@Zlength Int) (keys_after)) = nv)) (PreH3 : (ParallelPermutation vg vk groups_after keys_after)) (PreH4 : (PairCountPrefix vg vk nv retval)) (PreH5 : (2 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (2 <= m)) (PreH8 : (m <= 200000)) (PreH9 : (2 <= k)) (PreH10 : (k <= 300000)) (PreH11 : (n = ((@Zlength Int) (x_lines)))) (PreH12 : (m = ((@Zlength Int) (y_lines)))) (PreH13 : (k = ((@Zlength (Int × Int)) (people)))) (PreH14 : (((@Zlength Int) (person_x)) = k)) (PreH15 : (((@Zlength Int) (person_y)) = k)) (PreH16 : (Pre x_lines y_lines people)) (PreH17 : (StreetCoordinateBounds x_lines)) (PreH18 : (StreetCoordinateBounds y_lines)) (PreH19 : (PeopleCoordinateBounds people)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default))))))) (PreH21 : (((@Zlength Int) (vg)) = nv)) (PreH22 : (((@Zlength Int) (vk)) = nv)) (PreH23 : (((@Zlength Int) (hg)) = nh)) (PreH24 : (((@Zlength Int) (hk)) = nh)) (PreH25 : (((@Zlength Int) (vg_tail)) = (k - nv))) (PreH26 : (((@Zlength Int) (vk_tail)) = (k - nv))) (PreH27 : (((@Zlength Int) (hg_tail)) = (k - nh))) (PreH28 : (((@Zlength Int) (hk_tail)) = (k - nh))) (PreH29 : (ClassifiedPrefix x_lines y_lines people k vg vk hg hk)) (PreH30 : (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk)) ,
  (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.full ha_grp nh hg)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.full ha_key nh hk)
  ** (intArray.seg ha_key nh k hk_tail)
|--
  “ ((0 : Int) <= nh) ” &&
  “ (nh <= k) ” &&
  “ (k <= 300000) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (groups_after)) = nv) ” &&
  “ (((@Zlength Int) (keys_after)) = nv) ” &&
  “ (ParallelPermutation vg vk groups_after keys_after) ” &&
  “ (PairCountPrefix vg vk nv retval) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (2 <= m) ” &&
  “ (m <= 200000) ” &&
  “ (2 <= k) ” &&
  “ (k <= 300000) ” &&
  “ (n = ((@Zlength Int) (x_lines))) ” &&
  “ (m = ((@Zlength Int) (y_lines))) ” &&
  “ (k = ((@Zlength (Int × Int)) (people))) ” &&
  “ (((@Zlength Int) (person_x)) = k) ” &&
  “ (((@Zlength Int) (person_y)) = k) ” &&
  “ (Pre x_lines y_lines people) ” &&
  “ (StreetCoordinateBounds x_lines) ” &&
  “ (StreetCoordinateBounds y_lines) ” &&
  “ (PeopleCoordinateBounds people) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < k)) -> (((Znth q person_x (0 : Int)) = ((@Prod.fst Int Int) ((Znth q people __default)))) ∧ ((Znth q person_y (0 : Int)) = ((@Prod.snd Int Int) ((Znth q people __default)))))) ” &&
  “ (((@Zlength Int) (vg)) = nv) ” &&
  “ (((@Zlength Int) (vk)) = nv) ” &&
  “ (((@Zlength Int) (hg)) = nh) ” &&
  “ (((@Zlength Int) (hk)) = nh) ” &&
  “ (((@Zlength Int) (vg_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (vk_tail)) = (k - nv)) ” &&
  “ (((@Zlength Int) (hg_tail)) = (k - nh)) ” &&
  “ (((@Zlength Int) (hk_tail)) = (k - nh)) ” &&
  “ (ClassifiedPrefix x_lines y_lines people k vg vk hg hk) ” &&
  “ (ClassifiedCountsCorrect x_lines y_lines people k vg vk hg hk) ”
  &&  (intArray.full ha_grp nh hg)
  ** (intArray.full ha_key nh hk)
  ** (intArray.full va_grp nv groups_after)
  ** (intArray.full va_key nv keys_after)
  ** (intArray.full xs n x_lines)
  ** (intArray.full ys m y_lines)
  ** (intArray.full px k person_x)
  ** (intArray.full py k person_y)
  ** (intArray.seg va_grp nv k vg_tail)
  ** (intArray.seg va_key nv k vk_tail)
  ** (intArray.seg ha_grp nh k hg_tail)
  ** (intArray.seg ha_key nh k hk_tail)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_12_pure (programVariables := programVariables) -> solver_partial_solve_wit_12_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_strip_safety_wit_1 : strip_safety_wit_1 (programVariables := programVariables)
  proof_of_strip_safety_wit_2 : strip_safety_wit_2 (programVariables := programVariables)
  proof_of_strip_safety_wit_3 : strip_safety_wit_3 (programVariables := programVariables)
  proof_of_strip_safety_wit_5 : strip_safety_wit_5 (programVariables := programVariables)
  proof_of_strip_safety_wit_6 : strip_safety_wit_6 (programVariables := programVariables)
  proof_of_strip_safety_wit_7 : strip_safety_wit_7 (programVariables := programVariables)
  proof_of_strip_safety_wit_8 : strip_safety_wit_8 (programVariables := programVariables)
  proof_of_strip_safety_wit_9 : strip_safety_wit_9 (programVariables := programVariables)
  proof_of_strip_safety_wit_11 : strip_safety_wit_11 (programVariables := programVariables)
  proof_of_strip_safety_wit_12 : strip_safety_wit_12 (programVariables := programVariables)
  proof_of_strip_safety_wit_13 : strip_safety_wit_13 (programVariables := programVariables)
  proof_of_strip_safety_wit_14 : strip_safety_wit_14 (programVariables := programVariables)
  proof_of_strip_safety_wit_15 : strip_safety_wit_15 (programVariables := programVariables)
  proof_of_strip_safety_wit_17 : strip_safety_wit_17 (programVariables := programVariables)
  proof_of_strip_safety_wit_18 : strip_safety_wit_18 (programVariables := programVariables)
  proof_of_strip_safety_wit_19 : strip_safety_wit_19 (programVariables := programVariables)
  proof_of_strip_safety_wit_20 : strip_safety_wit_20 (programVariables := programVariables)
  proof_of_strip_safety_wit_21 : strip_safety_wit_21 (programVariables := programVariables)
  proof_of_strip_safety_wit_22 : strip_safety_wit_22 (programVariables := programVariables)
  proof_of_strip_safety_wit_23 : strip_safety_wit_23 (programVariables := programVariables)
  proof_of_strip_safety_wit_24 : strip_safety_wit_24 (programVariables := programVariables)
  proof_of_strip_safety_wit_25 : strip_safety_wit_25 (programVariables := programVariables)
  proof_of_strip_safety_wit_26 : strip_safety_wit_26 (programVariables := programVariables)
  proof_of_strip_safety_wit_27 : strip_safety_wit_27 (programVariables := programVariables)
  proof_of_strip_safety_wit_28 : strip_safety_wit_28 (programVariables := programVariables)
  proof_of_strip_safety_wit_29 : strip_safety_wit_29 (programVariables := programVariables)
  proof_of_strip_safety_wit_30 : strip_safety_wit_30 (programVariables := programVariables)
  proof_of_strip_safety_wit_31 : strip_safety_wit_31 (programVariables := programVariables)
  proof_of_strip_safety_wit_32 : strip_safety_wit_32 (programVariables := programVariables)
  proof_of_strip_safety_wit_33 : strip_safety_wit_33 (programVariables := programVariables)
  proof_of_strip_entail_wit_1 : strip_entail_wit_1 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_2 : strip_entail_wit_3_2 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_1 : strip_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_2 : strip_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_3 : strip_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_4 : strip_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_5 : strip_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_strip_partial_solve_wit_6 : strip_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_1 : sift_items_safety_wit_1 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_2 : sift_items_safety_wit_2 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_3 : sift_items_safety_wit_3 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_4 : sift_items_safety_wit_4 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_5 : sift_items_safety_wit_5 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_6 : sift_items_safety_wit_6 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_7 : sift_items_safety_wit_7 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_8 : sift_items_safety_wit_8 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_9 : sift_items_safety_wit_9 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_10 : sift_items_safety_wit_10 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_11 : sift_items_safety_wit_11 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_12 : sift_items_safety_wit_12 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_13 : sift_items_safety_wit_13 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_14 : sift_items_safety_wit_14 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_15 : sift_items_safety_wit_15 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_16 : sift_items_safety_wit_16 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_17 : sift_items_safety_wit_17 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_18 : sift_items_safety_wit_18 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_19 : sift_items_safety_wit_19 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_20 : sift_items_safety_wit_20 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_21 : sift_items_safety_wit_21 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_22 : sift_items_safety_wit_22 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_23 : sift_items_safety_wit_23 (programVariables := programVariables)
  proof_of_sift_items_safety_wit_24 : sift_items_safety_wit_24 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_2_1 : sift_items_entail_wit_2_1 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_2_2 : sift_items_entail_wit_2_2 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_2_3 : sift_items_entail_wit_2_3 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_2_4 : sift_items_entail_wit_2_4 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_3_1 : sift_items_entail_wit_3_1 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_3_2 : sift_items_entail_wit_3_2 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_3_3 : sift_items_entail_wit_3_3 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_6 : sift_items_entail_wit_6 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_1 : sift_items_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_2 : sift_items_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_3 : sift_items_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_4 : sift_items_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_5 : sift_items_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_6 : sift_items_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_7 : sift_items_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_8 : sift_items_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_9 : sift_items_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_10 : sift_items_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_11 : sift_items_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_12 : sift_items_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_13 : sift_items_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_14 : sift_items_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_15 : sift_items_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_16 : sift_items_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_17 : sift_items_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_18 : sift_items_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_19 : sift_items_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_20 : sift_items_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_21 : sift_items_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_22 : sift_items_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_23 : sift_items_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_24 : sift_items_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_25 : sift_items_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_sift_items_partial_solve_wit_26 : sift_items_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_2 : sort_items_safety_wit_2 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_3 : sort_items_safety_wit_3 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_4 : sort_items_safety_wit_4 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_5 : sort_items_safety_wit_5 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_6 : sort_items_safety_wit_6 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_7 : sort_items_safety_wit_7 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_8 : sort_items_safety_wit_8 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_9 : sort_items_safety_wit_9 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_10 : sort_items_safety_wit_10 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_11 : sort_items_safety_wit_11 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_12 : sort_items_safety_wit_12 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_13 : sort_items_safety_wit_13 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_14 : sort_items_safety_wit_14 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_15 : sort_items_safety_wit_15 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_16 : sort_items_safety_wit_16 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_17 : sort_items_safety_wit_17 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_18 : sort_items_safety_wit_18 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_19 : sort_items_safety_wit_19 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_20 : sort_items_safety_wit_20 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_21 : sort_items_safety_wit_21 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_1 : sort_items_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_2 : sort_items_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_3 : sort_items_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_4 : sort_items_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_5 : sort_items_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_6 : sort_items_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_7 : sort_items_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_8 : sort_items_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_9 : sort_items_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_10 : sort_items_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_1 : count_pairs_safety_wit_1 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_2 : count_pairs_safety_wit_2 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_3 : count_pairs_safety_wit_3 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_4 : count_pairs_safety_wit_4 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_5 : count_pairs_safety_wit_5 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_6 : count_pairs_safety_wit_6 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_8 : count_pairs_safety_wit_8 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_9 : count_pairs_safety_wit_9 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_10 : count_pairs_safety_wit_10 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_11 : count_pairs_safety_wit_11 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_12 : count_pairs_safety_wit_12 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_14 : count_pairs_safety_wit_14 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_15 : count_pairs_safety_wit_15 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_16 : count_pairs_safety_wit_16 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_17 : count_pairs_safety_wit_17 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_18 : count_pairs_safety_wit_18 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_19 : count_pairs_safety_wit_19 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_20 : count_pairs_safety_wit_20 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_21 : count_pairs_safety_wit_21 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_22 : count_pairs_safety_wit_22 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_23 : count_pairs_safety_wit_23 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_24 : count_pairs_safety_wit_24 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_26 : count_pairs_safety_wit_26 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_27 : count_pairs_safety_wit_27 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_28 : count_pairs_safety_wit_28 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_29 : count_pairs_safety_wit_29 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_30 : count_pairs_safety_wit_30 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_32 : count_pairs_safety_wit_32 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_33 : count_pairs_safety_wit_33 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_34 : count_pairs_safety_wit_34 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_35 : count_pairs_safety_wit_35 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_36 : count_pairs_safety_wit_36 (programVariables := programVariables)
  proof_of_count_pairs_partial_solve_wit_1 : count_pairs_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_count_pairs_partial_solve_wit_2 : count_pairs_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_count_pairs_partial_solve_wit_3 : count_pairs_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_count_pairs_partial_solve_wit_4 : count_pairs_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_count_pairs_partial_solve_wit_5 : count_pairs_partial_solve_wit_5 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_strip_safety_wit_4 : strip_safety_wit_4 (programVariables := programVariables)
  proof_of_strip_safety_wit_10 : strip_safety_wit_10 (programVariables := programVariables)
  proof_of_strip_safety_wit_16 : strip_safety_wit_16 (programVariables := programVariables)
  proof_of_strip_entail_wit_2_1 : strip_entail_wit_2_1 (programVariables := programVariables)
  proof_of_strip_entail_wit_2_2 : strip_entail_wit_2_2 (programVariables := programVariables)
  proof_of_strip_entail_wit_2_3 : strip_entail_wit_2_3 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_1 : strip_entail_wit_3_1 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_3 : strip_entail_wit_3_3 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_4 : strip_entail_wit_3_4 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_5 : strip_entail_wit_3_5 (programVariables := programVariables)
  proof_of_strip_entail_wit_3_6 : strip_entail_wit_3_6 (programVariables := programVariables)
  proof_of_strip_return_wit_1 : strip_return_wit_1 (programVariables := programVariables)
  proof_of_strip_return_wit_2 : strip_return_wit_2 (programVariables := programVariables)
  proof_of_strip_return_wit_3 : strip_return_wit_3 (programVariables := programVariables)
  proof_of_strip_return_wit_4 : strip_return_wit_4 (programVariables := programVariables)
  proof_of_strip_return_wit_5 : strip_return_wit_5 (programVariables := programVariables)
  proof_of_strip_return_wit_6 : strip_return_wit_6 (programVariables := programVariables)
  proof_of_item_less_return_wit_1 : item_less_return_wit_1 (programVariables := programVariables)
  proof_of_item_less_return_wit_2 : item_less_return_wit_2 (programVariables := programVariables)
  proof_of_item_less_return_wit_3 : item_less_return_wit_3 (programVariables := programVariables)
  proof_of_item_less_return_wit_4 : item_less_return_wit_4 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_1 : sift_items_entail_wit_1 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_4_1 : sift_items_entail_wit_4_1 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_4_2 : sift_items_entail_wit_4_2 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_4_3 : sift_items_entail_wit_4_3 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_4_4 : sift_items_entail_wit_4_4 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_5_1 : sift_items_entail_wit_5_1 (programVariables := programVariables)
  proof_of_sift_items_entail_wit_5_2 : sift_items_entail_wit_5_2 (programVariables := programVariables)
  proof_of_sift_items_return_wit_1 : sift_items_return_wit_1 (programVariables := programVariables)
  proof_of_sift_items_return_wit_2 : sift_items_return_wit_2 (programVariables := programVariables)
  proof_of_sort_items_safety_wit_1 : sort_items_safety_wit_1 (programVariables := programVariables)
  proof_of_sort_items_entail_wit_1 : sort_items_entail_wit_1 (programVariables := programVariables)
  proof_of_sort_items_entail_wit_2 : sort_items_entail_wit_2 (programVariables := programVariables)
  proof_of_sort_items_entail_wit_3 : sort_items_entail_wit_3 (programVariables := programVariables)
  proof_of_sort_items_entail_wit_4 : sort_items_entail_wit_4 (programVariables := programVariables)
  proof_of_sort_items_entail_wit_5 : sort_items_entail_wit_5 (programVariables := programVariables)
  proof_of_sort_items_return_wit_1 : sort_items_return_wit_1 (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_1_pure : sort_items_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_sort_items_partial_solve_wit_10_pure : sort_items_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_7 : count_pairs_safety_wit_7 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_13 : count_pairs_safety_wit_13 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_25 : count_pairs_safety_wit_25 (programVariables := programVariables)
  proof_of_count_pairs_safety_wit_31 : count_pairs_safety_wit_31 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_1 : count_pairs_entail_wit_1 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_2 : count_pairs_entail_wit_2 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_3 : count_pairs_entail_wit_3 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_4_1 : count_pairs_entail_wit_4_1 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_4_2 : count_pairs_entail_wit_4_2 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_5 : count_pairs_entail_wit_5 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_6 : count_pairs_entail_wit_6 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_7_1 : count_pairs_entail_wit_7_1 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_7_2 : count_pairs_entail_wit_7_2 (programVariables := programVariables)
  proof_of_count_pairs_entail_wit_8 : count_pairs_entail_wit_8 (programVariables := programVariables)
  proof_of_count_pairs_return_wit_1 : count_pairs_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_goal
