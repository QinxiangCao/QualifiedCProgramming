import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program
import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program_spec
import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program
open SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P2678_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  ((( &( "removed" ) )) # Int |->_)
  ** ((( &( "last" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "removed" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "last" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** (intArray.full a (n + 2) rocks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 2))) (PreH14 : ((0 : Int) <= removed)) (PreH15 : (removed < i)) (PreH16 : ((0 : Int) <= last)) (PreH17 : (last <= 1000000000)) (PreH18 : (EarliestLongestChain rocks distance i last removed)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def feasible_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH12 : (1 <= i)) (PreH13 : (i <= (n + 2))) (PreH14 : ((0 : Int) <= removed)) (PreH15 : (removed < i)) (PreH16 : ((0 : Int) <= last)) (PreH17 : (last <= 1000000000)) (PreH18 : (EarliestLongestChain rocks distance i last removed)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** (intArray.full a (n + 2) rocks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (i <= (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : ((0 : Int) <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH9 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2))) (PreH15 : ((0 : Int) <= removed)) (PreH16 : (removed < i)) (PreH17 : ((0 : Int) <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (((Znth i rocks (0 : Int)) - last) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i rocks (0 : Int)) - last)) ”
) ∨
(
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (i <= (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : ((0 : Int) <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH9 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2))) (PreH15 : ((0 : Int) <= removed)) (PreH16 : (removed < i)) (PreH17 : ((0 : Int) <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (((Znth i rocks (0 : Int)) - last) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i rocks (0 : Int)) - last)) ”
)

noncomputable def feasible_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (i <= (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : ((0 : Int) <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH9 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2))) (PreH15 : ((0 : Int) <= removed)) (PreH16 : (removed < i)) (PreH17 : ((0 : Int) <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (((Znth i rocks (0 : Int)) - last) <= INT_MAX) ”

noncomputable def feasible_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (i <= (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : ((0 : Int) <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH9 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2))) (PreH15 : ((0 : Int) <= removed)) (PreH16 : (removed < i)) (PreH17 : ((0 : Int) <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((INT_MIN) <= ((Znth i rocks (0 : Int)) - last)) ”

noncomputable def feasible_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((removed + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (removed + 1)) ”

noncomputable def feasible_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> ((removed + 1)))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> ((removed + 1)))
  ** ((( &( "last" ) )) # Int |-> (last))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> ((Znth i rocks (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "distance" ) )) # Int |-> (distance))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "removed" ) )) # Int |-> (removed))
  ** ((( &( "last" ) )) # Int |-> ((Znth i rocks (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= distance) ” &&
  “ (distance <= 1000000000) ” &&
  “ (distance <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 2)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (EarliestLongestChain rocks distance 1 (0 : Int) (0 : Int)) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance 1 (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : ((0 : Int) <= distance)) (PreH6 : (distance <= 1000000000)) (PreH7 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  (EarliestLongestChain rocks distance 1 (0 : Int) (0 : Int))

noncomputable def feasible_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= distance) ” &&
  “ (distance <= 1000000000) ” &&
  “ (distance <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 2)) ” &&
  “ ((0 : Int) <= (removed + 1)) ” &&
  “ ((removed + 1) < (i + 1)) ” &&
  “ ((0 : Int) <= last) ” &&
  “ (last <= 1000000000) ” &&
  “ (EarliestLongestChain rocks distance (i + 1) last (removed + 1)) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance (i + 1) last (removed + 1)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) < distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (EarliestLongestChain rocks distance (i + 1) last (removed + 1))

noncomputable def feasible_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= distance) ” &&
  “ (distance <= 1000000000) ” &&
  “ (distance <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 2)) ” &&
  “ ((0 : Int) <= removed) ” &&
  “ (removed < (i + 1)) ” &&
  “ ((0 : Int) <= (Znth i rocks (0 : Int))) ” &&
  “ ((Znth i rocks (0 : Int)) <= 1000000000) ” &&
  “ (EarliestLongestChain rocks distance (i + 1) (Znth i rocks (0 : Int)) removed) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  TT && emp 
|--
  “ (EarliestLongestChain rocks distance (i + 1) (Znth i rocks (0 : Int)) removed) ” &&
  “ ((Znth i rocks (0 : Int)) <= 1000000000) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (EarliestLongestChain rocks distance (i + 1) (Znth i rocks (0 : Int)) removed)

noncomputable def feasible_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  ((Znth i rocks (0 : Int)) <= 1000000000)

noncomputable def feasible_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((CanJump rocks budget distance)) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  TT && emp 
|--
  “ ¬((CanJump rocks budget distance)) ”
  &&  emp
)

noncomputable def feasible_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed > budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  ¬((CanJump rocks budget distance))

noncomputable def feasible_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (1 ≠ (0 : Int)) ” &&
  “ (CanJump rocks budget distance) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  TT && emp 
|--
  “ (CanJump rocks budget distance) ”
  &&  emp
)

noncomputable def feasible_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (removed <= budget)) (PreH2 : (i > (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (CanJump rocks budget distance)

noncomputable def feasible_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (i <= (n + 1))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : ((0 : Int) <= distance)) (PreH7 : (distance <= 1000000000)) (PreH8 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH9 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 2))) (PreH15 : ((0 : Int) <= removed)) (PreH16 : (removed < i)) (PreH17 : ((0 : Int) <= last)) (PreH18 : (last <= 1000000000)) (PreH19 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= distance) ” &&
  “ (distance <= 1000000000) ” &&
  “ (distance <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 2)) ” &&
  “ ((0 : Int) <= removed) ” &&
  “ (removed < i) ” &&
  “ ((0 : Int) <= last) ” &&
  “ (last <= 1000000000) ” &&
  “ (EarliestLongestChain rocks distance i last removed) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i rocks (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) (n + 2) rocks)

noncomputable def feasible_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (distance : Int) (budget : Int) (i : Int) (removed : Int) (last : Int) ,
forall (PreH1 : (((Znth i rocks (0 : Int)) - last) >= distance)) (PreH2 : (i <= (n + 1))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= budget)) (PreH6 : (budget <= n)) (PreH7 : ((0 : Int) <= distance)) (PreH8 : (distance <= 1000000000)) (PreH9 : (distance <= (Znth (n + 1) rocks (0 : Int)))) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : (mono_inc rocks)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH14 : (1 <= i)) (PreH15 : (i <= (n + 2))) (PreH16 : ((0 : Int) <= removed)) (PreH17 : (removed < i)) (PreH18 : ((0 : Int) <= last)) (PreH19 : (last <= 1000000000)) (PreH20 : (EarliestLongestChain rocks distance i last removed)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (((Znth i rocks (0 : Int)) - last) >= distance) ” &&
  “ (i <= (n + 1)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= distance) ” &&
  “ (distance <= 1000000000) ” &&
  “ (distance <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (1 <= i) ” &&
  “ (i <= (n + 2)) ” &&
  “ ((0 : Int) <= removed) ” &&
  “ (removed < i) ” &&
  “ ((0 : Int) <= last) ” &&
  “ (last <= 1000000000) ” &&
  “ (EarliestLongestChain rocks distance i last removed) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i rocks (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) (n + 2) rocks)

noncomputable def P2678_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def P2678_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def P2678_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ”

noncomputable def P2678_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def P2678_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((((hi - lo) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def P2678_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ (((hi - lo) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((hi - lo) + 1)) ”

noncomputable def P2678_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def P2678_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2678_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def P2678_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def P2678_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval ≠ (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ False ”

noncomputable def P2678_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

noncomputable def P2678_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ”

noncomputable def P2678_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def P2678_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def P2678_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  (intArray.full a (n + 2) rocks)
|--
  EX answer : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= length) ” &&
  “ (length <= length) ” &&
  “ (JumpOptimum rocks budget answer) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (budget : Int) (length : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= budget)) (PreH4 : (budget <= n)) (PreH5 : (1 <= length)) (PreH6 : (length <= 1000000000)) (PreH7 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH8 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH9 : (mono_inc rocks)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) ,
  TT && emp 
|--
  EX answer : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ (JumpOptimum rocks budget answer) ”
  &&  emp
)

noncomputable def P2678_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) ” &&
  “ (lo < hi) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer) ” &&
  “ (answer <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full a (n + 2) rocks)

noncomputable def P2678_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (retval = (0 : Int)) ” &&
  “ ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) ” &&
  “ (lo < hi) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer) ” &&
  “ (answer <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.full a (n + 2) rocks)

noncomputable def P2678_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval ≠ (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ (lo < hi) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer) ” &&
  “ (answer <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full a (n + 2) rocks)

noncomputable def P2678_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval ≠ (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (retval ≠ (0 : Int)) ” &&
  “ (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ (lo < hi) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer) ” &&
  “ (answer <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full a (n + 2) rocks)

noncomputable def P2678_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval ≠ (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  EX answer_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= answer_2) ” &&
  “ (answer_2 <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer_2) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2)))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  EX answer_2 : Int,
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= answer_2) ” &&
  “ (answer_2 <= hi) ” &&
  “ (JumpOptimum rocks budget answer_2) ”
  &&  emp
)

noncomputable def P2678_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  (intArray.full a (n + 2) rocks)
|--
  EX answer_2 : Int,
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer_2) ” &&
  “ (answer_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= length) ” &&
  “ (JumpOptimum rocks budget answer_2) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) (retval : Int) ,
forall (PreH1 : (retval = (0 : Int))) (PreH2 : ¬((CanJump rocks budget (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH3 : (lo < hi)) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= budget)) (PreH7 : (budget <= n)) (PreH8 : (1 <= length)) (PreH9 : (length <= 1000000000)) (PreH10 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH11 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH12 : (mono_inc rocks)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= answer)) (PreH17 : (answer <= hi)) (PreH18 : (hi <= length)) (PreH19 : (JumpOptimum rocks budget answer)) (PreH20 : (retval = (0 : Int))) ,
  TT && emp 
|--
  EX answer_2 : Int,
  “ (lo <= answer_2) ” &&
  “ (answer_2 <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ (JumpOptimum rocks budget answer_2) ”
  &&  emp
)

noncomputable def P2678_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ (JumpOptimum rocks budget lo) ”
  &&  (intArray.full a (n + 2) rocks)
) ∨
(
forall (rocks : (List Int)) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  TT && emp 
|--
  “ (JumpOptimum rocks budget lo) ”
  &&  emp
)

noncomputable def P2678_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  (JumpOptimum rocks budget lo)

noncomputable def P2678_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= length) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 50000)) (PreH16 : ((0 : Int) <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH21 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH22 : (mono_inc rocks)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= length) ”
)

noncomputable def P2678_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 50000)) (PreH16 : ((0 : Int) <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH21 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH22 : (mono_inc rocks)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def P2678_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 50000)) (PreH16 : ((0 : Int) <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH21 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH22 : (mono_inc rocks)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ”

noncomputable def P2678_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (length <= INT_MAX)) (PreH4 : (budget <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (length >= INT_MIN)) (PreH10 : (budget >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH13 : (lo < hi)) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 50000)) (PreH16 : ((0 : Int) <= budget)) (PreH17 : (budget <= n)) (PreH18 : (1 <= length)) (PreH19 : (length <= 1000000000)) (PreH20 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH21 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH22 : (mono_inc rocks)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= answer)) (PreH27 : (answer <= hi)) (PreH28 : (hi <= length)) (PreH29 : (JumpOptimum rocks budget answer)) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "budget" ) )) # Int |-> (budget))
  ** ((( &( "length" ) )) # Int |-> (length))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full a (n + 2) rocks)
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= length) ”

noncomputable def P2678_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rocks : (List Int)) (a : Int) (n : Int) (budget : Int) (length : Int) (answer : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= budget)) (PreH5 : (budget <= n)) (PreH6 : (1 <= length)) (PreH7 : (length <= 1000000000)) (PreH8 : ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int))) (PreH9 : ((Znth (n + 1) rocks (0 : Int)) = length)) (PreH10 : (mono_inc rocks)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks)) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= answer)) (PreH15 : (answer <= hi)) (PreH16 : (hi <= length)) (PreH17 : (JumpOptimum rocks budget answer)) ,
  (intArray.full a (n + 2) rocks)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= (Znth (n + 1) rocks (0 : Int))) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ (lo < hi) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= budget) ” &&
  “ (budget <= n) ” &&
  “ (1 <= length) ” &&
  “ (length <= 1000000000) ” &&
  “ ((Znth (0 : Int) rocks (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth (n + 1) rocks (0 : Int)) = length) ” &&
  “ (mono_inc rocks) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) rocks) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000000)) rocks) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= answer) ” &&
  “ (answer <= hi) ” &&
  “ (hi <= length) ” &&
  “ (JumpOptimum rocks budget answer) ”
  &&  (intArray.full a (n + 2) rocks)

noncomputable def P2678_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  P2678_partial_solve_wit_1_pure (programVariables := programVariables) -> P2678_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_feasible_safety_wit_1 : feasible_safety_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_2 : feasible_safety_wit_2 (programVariables := programVariables)
  proof_of_feasible_safety_wit_3 : feasible_safety_wit_3 (programVariables := programVariables)
  proof_of_feasible_safety_wit_4 : feasible_safety_wit_4 (programVariables := programVariables)
  proof_of_feasible_safety_wit_5 : feasible_safety_wit_5 (programVariables := programVariables)
  proof_of_feasible_safety_wit_7 : feasible_safety_wit_7 (programVariables := programVariables)
  proof_of_feasible_safety_wit_8 : feasible_safety_wit_8 (programVariables := programVariables)
  proof_of_feasible_safety_wit_9 : feasible_safety_wit_9 (programVariables := programVariables)
  proof_of_feasible_safety_wit_10 : feasible_safety_wit_10 (programVariables := programVariables)
  proof_of_feasible_safety_wit_11 : feasible_safety_wit_11 (programVariables := programVariables)
  proof_of_feasible_safety_wit_12 : feasible_safety_wit_12 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_P2678_safety_wit_1 : P2678_safety_wit_1 (programVariables := programVariables)
  proof_of_P2678_safety_wit_3 : P2678_safety_wit_3 (programVariables := programVariables)
  proof_of_P2678_safety_wit_4 : P2678_safety_wit_4 (programVariables := programVariables)
  proof_of_P2678_safety_wit_5 : P2678_safety_wit_5 (programVariables := programVariables)
  proof_of_P2678_safety_wit_6 : P2678_safety_wit_6 (programVariables := programVariables)
  proof_of_P2678_safety_wit_7 : P2678_safety_wit_7 (programVariables := programVariables)
  proof_of_P2678_safety_wit_8 : P2678_safety_wit_8 (programVariables := programVariables)
  proof_of_P2678_safety_wit_9 : P2678_safety_wit_9 (programVariables := programVariables)
  proof_of_P2678_safety_wit_11 : P2678_safety_wit_11 (programVariables := programVariables)
  proof_of_P2678_entail_wit_2_1 : P2678_entail_wit_2_1 (programVariables := programVariables)
  proof_of_P2678_entail_wit_2_2 : P2678_entail_wit_2_2 (programVariables := programVariables)
  proof_of_P2678_entail_wit_3_1 : P2678_entail_wit_3_1 (programVariables := programVariables)
  proof_of_P2678_entail_wit_3_2 : P2678_entail_wit_3_2 (programVariables := programVariables)
  proof_of_P2678_partial_solve_wit_1 : P2678_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_6 : feasible_safety_wit_6 (programVariables := programVariables)
  proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_1 : feasible_entail_wit_2_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_2 : feasible_entail_wit_2_2 (programVariables := programVariables)
  proof_of_feasible_return_wit_1 : feasible_return_wit_1 (programVariables := programVariables)
  proof_of_feasible_return_wit_2 : feasible_return_wit_2 (programVariables := programVariables)
  proof_of_P2678_safety_wit_2 : P2678_safety_wit_2 (programVariables := programVariables)
  proof_of_P2678_safety_wit_10 : P2678_safety_wit_10 (programVariables := programVariables)
  proof_of_P2678_entail_wit_1 : P2678_entail_wit_1 (programVariables := programVariables)
  proof_of_P2678_entail_wit_4_1 : P2678_entail_wit_4_1 (programVariables := programVariables)
  proof_of_P2678_entail_wit_4_2 : P2678_entail_wit_4_2 (programVariables := programVariables)
  proof_of_P2678_return_wit_1 : P2678_return_wit_1 (programVariables := programVariables)
  proof_of_P2678_partial_solve_wit_1_pure : P2678_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_goal
