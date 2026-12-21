import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P071_2044H_hard_demon_problem_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def rect_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ”
)

noncomputable def rect_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ”

noncomputable def rect_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((-9223372036854775808) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ”

noncomputable def rect_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((((x1 - 1) * stride) + y1) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((x1 - 1) * stride) + y1) - 1)) ”

noncomputable def rect_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((x1 - 1) * stride) + y1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x1 - 1) * stride) + y1)) ”

noncomputable def rect_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((x1 - 1) * stride) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x1 - 1) * stride)) ”

noncomputable def rect_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x1 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 - 1)) ”

noncomputable def rect_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int)))) ”
)

noncomputable def rect_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) <= 9223372036854775807) ”

noncomputable def rect_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((-9223372036854775808) <= (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int)))) ”

noncomputable def rect_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((x2 * stride) + y1) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x2 * stride) + y1) - 1)) ”

noncomputable def rect_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((x2 * stride) + y1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x2 * stride) + y1)) ”

noncomputable def rect_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x2 * stride) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x2 * stride)) ”

noncomputable def rect_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int)))) ”
)

noncomputable def rect_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) <= 9223372036854775807) ”

noncomputable def rect_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((-9223372036854775808) <= ((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int)))) ”

noncomputable def rect_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((((x1 - 1) * stride) + y2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((x1 - 1) * stride) + y2)) ”

noncomputable def rect_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (((x1 - 1) * stride) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x1 - 1) * stride)) ”

noncomputable def rect_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ ((x1 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x1 - 1)) ”

noncomputable def rect_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (int64Array.full p (stride * stride) values)
|--
  “ (((x2 * stride) + y2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((x2 * stride) + y2)) ”

noncomputable def rect_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (int64Array.full p (stride * stride) values)
|--
  “ ((x2 * stride) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (x2 * stride)) ”

noncomputable def rect_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rect_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rect_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rect_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def rect_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (2 <= stride)) (PreH2 : (stride <= 2001)) (PreH3 : (1 <= x1)) (PreH4 : (x1 <= x2)) (PreH5 : (x2 < stride)) (PreH6 : (1 <= y1)) (PreH7 : (y1 <= y2)) (PreH8 : (y2 < stride)) (PreH9 : ((0 : Int) <= bound)) (PreH10 : (bound <= 4002000000000000)) (PreH11 : (((@Zlength Int) (values)) = (stride * stride))) (PreH12 : (RectanglesBounded values stride bound)) (PreH13 : (RectIntermediatesSafe values stride)) ,
  ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "stride" ) )) # Int |-> (stride))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (int64Array.full p (stride * stride) values)
) ∨
(
forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  TT && emp 
|--
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ”
  &&  emp
)

noncomputable def rect_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))

noncomputable def rect_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  ((((x2 * stride) + y1) - 1) < (stride * stride))

noncomputable def rect_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  ((((x1 - 1) * stride) + y2) < (stride * stride))

noncomputable def rect_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : (y2 <= INT_MAX)) (PreH2 : (x2 <= INT_MAX)) (PreH3 : (y1 <= INT_MAX)) (PreH4 : (x1 <= INT_MAX)) (PreH5 : (stride <= INT_MAX)) (PreH6 : (y2 >= INT_MIN)) (PreH7 : (x2 >= INT_MIN)) (PreH8 : (y1 >= INT_MIN)) (PreH9 : (x1 >= INT_MIN)) (PreH10 : (stride >= INT_MIN)) (PreH11 : (2 <= stride)) (PreH12 : (stride <= 2001)) (PreH13 : (1 <= x1)) (PreH14 : (x1 <= x2)) (PreH15 : (x2 < stride)) (PreH16 : (1 <= y1)) (PreH17 : (y1 <= y2)) (PreH18 : (y2 < stride)) (PreH19 : ((0 : Int) <= bound)) (PreH20 : (bound <= 4002000000000000)) (PreH21 : (((@Zlength Int) (values)) = (stride * stride))) (PreH22 : (RectanglesBounded values stride bound)) (PreH23 : (RectIntermediatesSafe values stride)) ,
  (((x2 * stride) + y2) < (stride * stride))

noncomputable def rect_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) = (RectLookup (values) (stride) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ” &&
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= bound) ”
  &&  (int64Array.full p (stride * stride) values)
) ∨
(
forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  TT && emp 
|--
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= bound) ” &&
  “ ((0 : Int) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int)))) ” &&
  “ (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) = (RectLookup (values) (stride) (x1) (y1) (x2) (y2))) ”
  &&  emp
)

noncomputable def rect_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) <= bound)

noncomputable def rect_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  ((0 : Int) <= ((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))))

noncomputable def rect_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (((((Znth ((x2 * stride) + y2) values (0 : Int)) - (Znth (((x1 - 1) * stride) + y2) values (0 : Int))) - (Znth (((x2 * stride) + y1) - 1) values (0 : Int))) + (Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))) = (RectLookup (values) (stride) (x1) (y1) (x2) (y2)))

noncomputable def rect_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  (((p + (((x2 * stride) + y2) * sizeof(INT64)))) # Int64 |-> ((Znth ((x2 * stride) + y2) values (0 : Int))))
  ** (int64Array.missing_i p ((x2 * stride) + y2) (0 : Int) (stride * stride) values)

noncomputable def rect_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  (((p + ((((x1 - 1) * stride) + y2) * sizeof(INT64)))) # Int64 |-> ((Znth (((x1 - 1) * stride) + y2) values (0 : Int))))
  ** (int64Array.missing_i p (((x1 - 1) * stride) + y2) (0 : Int) (stride * stride) values)

noncomputable def rect_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  (((p + ((((x2 * stride) + y1) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((x2 * stride) + y1) - 1) values (0 : Int))))
  ** (int64Array.missing_i p (((x2 * stride) + y1) - 1) (0 : Int) (stride * stride) values)

noncomputable def rect_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (bound : Int) (p : Int) (stride : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) ,
forall (PreH1 : ((0 : Int) <= ((x2 * stride) + y2))) (PreH2 : (((x2 * stride) + y2) < (stride * stride))) (PreH3 : ((0 : Int) <= (((x1 - 1) * stride) + y2))) (PreH4 : ((((x1 - 1) * stride) + y2) < (stride * stride))) (PreH5 : ((0 : Int) <= (((x2 * stride) + y1) - 1))) (PreH6 : ((((x2 * stride) + y1) - 1) < (stride * stride))) (PreH7 : ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1))) (PreH8 : (((((x1 - 1) * stride) + y1) - 1) < (stride * stride))) (PreH9 : (2 <= stride)) (PreH10 : (stride <= 2001)) (PreH11 : (1 <= x1)) (PreH12 : (x1 <= x2)) (PreH13 : (x2 < stride)) (PreH14 : (1 <= y1)) (PreH15 : (y1 <= y2)) (PreH16 : (y2 < stride)) (PreH17 : ((0 : Int) <= bound)) (PreH18 : (bound <= 4002000000000000)) (PreH19 : (((@Zlength Int) (values)) = (stride * stride))) (PreH20 : (RectanglesBounded values stride bound)) (PreH21 : (RectIntermediatesSafe values stride)) ,
  (int64Array.full p (stride * stride) values)
|--
  “ ((0 : Int) <= ((x2 * stride) + y2)) ” &&
  “ (((x2 * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x1 - 1) * stride) + y2)) ” &&
  “ ((((x1 - 1) * stride) + y2) < (stride * stride)) ” &&
  “ ((0 : Int) <= (((x2 * stride) + y1) - 1)) ” &&
  “ ((((x2 * stride) + y1) - 1) < (stride * stride)) ” &&
  “ ((0 : Int) <= ((((x1 - 1) * stride) + y1) - 1)) ” &&
  “ (((((x1 - 1) * stride) + y1) - 1) < (stride * stride)) ” &&
  “ (2 <= stride) ” &&
  “ (stride <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < stride) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < stride) ” &&
  “ ((0 : Int) <= bound) ” &&
  “ (bound <= 4002000000000000) ” &&
  “ (((@Zlength Int) (values)) = (stride * stride)) ” &&
  “ (RectanglesBounded values stride bound) ” &&
  “ (RectIntermediatesSafe values stride) ”
  &&  (((p + (((((x1 - 1) * stride) + y1) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((((x1 - 1) * stride) + y1) - 1) values (0 : Int))))
  ** (int64Array.missing_i p ((((x1 - 1) * stride) + y1) - 1) (0 : Int) (stride * stride) values)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH4 : (MatrixValuesBounded matrix_data n)) (PreH5 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH6 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH7 : (QueriesBounded queries_data n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH9 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH10 : (RawQueriesEncode queries_data raw_queries)) ,
  ((( &( "S" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((n + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n + 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH4 : (MatrixValuesBounded matrix_data n)) (PreH5 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH6 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH7 : (QueriesBounded queries_data n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH9 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH10 : (RawQueriesEncode queries_data raw_queries)) ,
  ((( &( "S" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (int64Array.full retval_3 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** ((( &( "col" ) )) # Ptr |-> (retval_3))
  ** (int64Array.full retval_2 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** ((( &( "row" ) )) # Ptr |-> (retval_2))
  ** (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** ((( &( "sum" ) )) # Ptr |-> (retval))
  ** ((( &( "cells" ) )) # UInt |-> (((n + 1) * (n + 1))))
  ** ((( &( "S" ) )) # Int |-> ((n + 1)))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((i - 1) * n) + j) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((((i - 1) * n) + j) - 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((i - 1) * n) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((i - 1) * n) + j)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((i - 1) * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i - 1) * n)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "x" ) )) # Int64 |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int)))) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int)))) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_16_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_16_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int)))) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_18_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_18_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int)))) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i)) ”
)

noncomputable def solver_safety_wit_19_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_19_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_23_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_23_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int)))) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int)))) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int)))) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j)) ”
)

noncomputable def solver_safety_wit_25_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_25_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((-9223372036854775808) <= ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) (col_l)))
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) (col_l)))
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x2" ) )) # Int |-> ((Znth ((4 * i) + 2) raw_queries (0 : Int))))
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((4 * i) + 3) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((4 * i) + 3)) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x2" ) )) # Int |-> ((Znth ((4 * i) + 2) raw_queries (0 : Int))))
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((4 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 * i)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x2" ) )) # Int |-> ((Znth ((4 * i) + 2) raw_queries (0 : Int))))
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x2" ) )) # Int |-> ((Znth ((4 * i) + 2) raw_queries (0 : Int))))
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (3 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 3) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((4 * i) + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((4 * i) + 2)) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((4 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 * i)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x2" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "y1" ) )) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y1" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((4 * i) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((4 * i) + 1)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y1" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((4 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 * i)) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y1" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "y1" ) )) # Int |->_)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "x1" ) )) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x1" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((4 * i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (4 * i)) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "x1" ) )) # Int |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (4 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 4) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |->_)
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y2 - y1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((y2 - y1) + 1)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |->_)
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((y2 - y1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y2 - y1)) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |->_)
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval))) ”
)

noncomputable def solver_safety_wit_50_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_50_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval))) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y1 - 1) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((y1 - 1) * retval)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y1 - 1) * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((y1 - 1) * retval)) ”
)

noncomputable def solver_safety_wit_51_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((y1 - 1) * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_51_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= ((y1 - 1) * retval)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((y1 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (y1 - 1)) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3)) ”
)

noncomputable def solver_safety_wit_53_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_53_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3)) ”

noncomputable def solver_safety_wit_54 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((y2 - y1) + 1) * (retval_2 - (x1 * retval)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (((y2 - y1) + 1) * (retval_2 - (x1 * retval)))) ”
)

noncomputable def solver_safety_wit_54_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_54_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (((y2 - y1) + 1) * (retval_2 - (x1 * retval)))) ”

noncomputable def solver_safety_wit_55 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((retval_2 - (x1 * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 - (x1 * retval))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((retval_2 - (x1 * retval)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (retval_2 - (x1 * retval))) ”
)

noncomputable def solver_safety_wit_55_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((retval_2 - (x1 * retval)) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_55_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (retval_2 - (x1 * retval))) ”

noncomputable def solver_safety_wit_56 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((x1 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x1 * retval)) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((x1 * retval) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (x1 * retval)) ”
)

noncomputable def solver_safety_wit_56_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((x1 * retval) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_56_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((-9223372036854775808) <= (x1 * retval)) ”

noncomputable def solver_safety_wit_57 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "w" ) )) # Int64 |-> (((y2 - y1) + 1)))
  ** (int64Array.full col (S * S) col_l)
  ** ((( &( "cs" ) )) # Int64 |-> (retval_3))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_58 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_59 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  (int64Array.full retval_3 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval_2 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  EX sum_l : (List Int), EX row_l : (List Int), EX col_l : (List Int),
  “ ((n + 1) = (n + 1)) ” &&
  “ (((n + 1) * (n + 1)) = ((n + 1) * (n + 1))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) (1 * (n + 1))) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full retval ((n + 1) * (n + 1)) sum_l)
  ** (int64Array.full retval_2 ((n + 1) * (n + 1)) row_l)
  ** (int64Array.full retval_3 ((n + 1) * (n + 1)) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) n (n + 1) (1 * (n + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 ≠ (0 : Int))) (PreH2 : (retval_2 ≠ (0 : Int))) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH7 : (MatrixValuesBounded matrix_data n)) (PreH8 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH12 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH13 : (RawQueriesEncode queries_data raw_queries)) ,
  (PrefixTables matrix_data ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))) n (n + 1) (1 * (n + 1)))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i * S) + 1)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i * (n + 1)) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i * (n + 1)) + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j <= n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (S >= INT_MIN)) (PreH11 : (q >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j <= n)) (PreH14 : (S = (n + 1))) (PreH15 : (cells = (S * S))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : (1 <= q)) (PreH19 : (q <= 1000000)) (PreH20 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH21 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH22 : (MatrixValuesBounded matrix_data n)) (PreH23 : (QueriesBounded queries_data n)) (PreH24 : (RawQueriesEncode queries_data raw_queries)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= (n + 1))) (PreH29 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (j <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (S >= INT_MIN)) (PreH11 : (q >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (j <= n)) (PreH14 : (S = (n + 1))) (PreH15 : (cells = (S * S))) (PreH16 : (1 <= n)) (PreH17 : (n <= 2000)) (PreH18 : (1 <= q)) (PreH19 : (q <= 1000000)) (PreH20 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH21 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH22 : (MatrixValuesBounded matrix_data n)) (PreH23 : (QueriesBounded queries_data n)) (PreH24 : (RawQueriesEncode queries_data raw_queries)) (PreH25 : (1 <= i)) (PreH26 : (i <= n)) (PreH27 : (1 <= j)) (PreH28 : (j <= (n + 1))) (PreH29 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (((((i - 1) * n) + j) - 1) < (n * n))

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  ((( &( "z" ) )) # UInt |-> (((i * S) + j)))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** ((( &( "x" ) )) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (((i * (n + 1)) + j) < (S * S)) ” &&
  “ ((((i * (n + 1)) + j) - 1) < (S * S)) ” &&
  “ ((((i * (n + 1)) + j) - (n + 1)) < (S * S)) ” &&
  “ (((((i * (n + 1)) + j) - (n + 1)) - 1) < (S * S)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (((i * (n + 1)) + j) < (S * S))

noncomputable def solver_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((((i * (n + 1)) + j) - 1) < (S * S))

noncomputable def solver_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  ((((i * (n + 1)) + j) - (n + 1)) < (S * S))

noncomputable def solver_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH3 : (((i * S) + j) <= UINT_MAX)) (PreH4 : (((i * S) + j) >= (0 : Int))) (PreH5 : (j <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (j >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH12 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH13 : (cells <= UINT_MAX)) (PreH14 : (cells >= (0 : Int))) (PreH15 : (S <= INT_MAX)) (PreH16 : (q <= INT_MAX)) (PreH17 : (S >= INT_MIN)) (PreH18 : (q >= INT_MIN)) (PreH19 : (j <= n)) (PreH20 : (S = (n + 1))) (PreH21 : (cells = (S * S))) (PreH22 : (1 <= n)) (PreH23 : (n <= 2000)) (PreH24 : (1 <= q)) (PreH25 : (q <= 1000000)) (PreH26 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH27 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH28 : (MatrixValuesBounded matrix_data n)) (PreH29 : (QueriesBounded queries_data n)) (PreH30 : (RawQueriesEncode queries_data raw_queries)) (PreH31 : (1 <= i)) (PreH32 : (i <= n)) (PreH33 : (1 <= j)) (PreH34 : (j <= (n + 1))) (PreH35 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (((((i * (n + 1)) + j) - (n + 1)) - 1) < (S * S))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i + 1) * S)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i + 1) * (n + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= j)) (PreH16 : (j <= (n + 1))) (PreH17 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (PrefixTables matrix_data sum_l row_l col_l n (n + 1) ((i + 1) * (n + 1)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * S) + j) - S) col_l (0 : Int))) + (Znth (((i * S) + j) - 1) col_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) col_l (0 : Int)))) (col_l)))
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= (j + 1)) ” &&
  “ ((j + 1) <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l_2 row_l_2 col_l_2 n S ((i * S) + (j + 1))) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  TT && emp 
|--
  “ (PrefixTables matrix_data ((@replace_Znth Int) (((i * (n + 1)) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * (n + 1)) + j) - (n + 1)) sum_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) sum_l (0 : Int)))) (sum_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * (n + 1)) + j) - (n + 1)) row_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) row_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) row_l (0 : Int)))) (row_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * (n + 1)) + j) - (n + 1)) col_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) col_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) col_l (0 : Int)))) (col_l)) n (n + 1) ((i * (n + 1)) + (j + 1))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (PrefixTables matrix_data ((@replace_Znth Int) (((i * (n + 1)) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * (n + 1)) + j) - (n + 1)) sum_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) sum_l (0 : Int)))) (sum_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * (n + 1)) + j) - (n + 1)) row_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) row_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) row_l (0 : Int)))) (row_l)) ((@replace_Znth Int) (((i * (n + 1)) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * j) + (Znth (((i * (n + 1)) + j) - (n + 1)) col_l (0 : Int))) + (Znth (((i * (n + 1)) + j) - 1) col_l (0 : Int))) - (Znth ((((i * (n + 1)) + j) - (n + 1)) - 1) col_l (0 : Int)))) (col_l)) n (n + 1) ((i * (n + 1)) + (j + 1)))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  TT && emp 
|--
  “ (TablesReady matrix_data sum_l row_l col_l n (n + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i > n)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : (1 <= i)) (PreH14 : (i <= (n + 1))) (PreH15 : (PrefixTables matrix_data sum_l row_l col_l n S (i * S))) ,
  (TablesReady matrix_data sum_l row_l col_l n (n + 1))

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= q) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result (0 : Int)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) (0 : Int) result)
  ** (int64Array.undef_seg out (0 : Int) q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  TT && emp 
|--
  “ (OutputPrefix matrix_data n queries_data (@List.nil Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) ,
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : (TablesReady matrix_data sum_l row_l col_l n S)) ,
  (OutputPrefix matrix_data n queries_data (@List.nil Int) (0 : Int))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= (Znth (4 * i) raw_queries (0 : Int))) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) <= (Znth ((4 * i) + 2) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) < S) ” &&
  “ (1 <= (Znth ((4 * i) + 1) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) <= (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) < S) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (RectanglesBounded sum_l_2 S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l_2 S 4002000000000000) ” &&
  “ (RectanglesBounded col_l_2 S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l_2 S) ” &&
  “ (RectIntermediatesSafe row_l_2 S) ” &&
  “ (RectIntermediatesSafe col_l_2 S) ” &&
  “ (QueryArithmeticSafe sum_l_2 row_l_2 col_l_2 S (Znth (4 * i) raw_queries (0 : Int)) (Znth ((4 * i) + 1) raw_queries (0 : Int)) (Znth ((4 * i) + 2) raw_queries (0 : Int)) (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (OutputPrefix matrix_data n queries_data result_2 i) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result_2)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ (QueryArithmeticSafe sum_l row_l col_l (n + 1) (Znth (4 * i) raw_queries (0 : Int)) (Znth ((4 * i) + 1) raw_queries (0 : Int)) (Znth ((4 * i) + 2) raw_queries (0 : Int)) (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (RectIntermediatesSafe col_l (n + 1)) ” &&
  “ (RectIntermediatesSafe row_l (n + 1)) ” &&
  “ (RectIntermediatesSafe sum_l (n + 1)) ” &&
  “ (RectanglesBounded col_l (n + 1) 4002000000000000) ” &&
  “ (RectanglesBounded row_l (n + 1) 4002000000000000) ” &&
  “ (RectanglesBounded sum_l (n + 1) (4 * (Z.pow (10) (12)))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) < (n + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) <= (Znth ((4 * i) + 3) raw_queries (0 : Int))) ” &&
  “ (1 <= (Znth ((4 * i) + 1) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) < (n + 1)) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) <= (Znth ((4 * i) + 2) raw_queries (0 : Int))) ” &&
  “ (1 <= (Znth (4 * i) raw_queries (0 : Int))) ” &&
  “ ((Znth ((4 * i) + 3) raw_queries (0 : Int)) = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 2) raw_queries (0 : Int)) = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth ((4 * i) + 1) raw_queries (0 : Int)) = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ ((Znth (4 * i) raw_queries (0 : Int)) = ((zquad_1 ((Znth i queries_data __default))) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (QueryArithmeticSafe sum_l row_l col_l (n + 1) (Znth (4 * i) raw_queries (0 : Int)) (Znth ((4 * i) + 1) raw_queries (0 : Int)) (Znth ((4 * i) + 2) raw_queries (0 : Int)) (Znth ((4 * i) + 3) raw_queries (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectIntermediatesSafe col_l (n + 1))

noncomputable def solver_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectIntermediatesSafe row_l (n + 1))

noncomputable def solver_entail_wit_9_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectIntermediatesSafe sum_l (n + 1))

noncomputable def solver_entail_wit_9_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectanglesBounded col_l (n + 1) 4002000000000000)

noncomputable def solver_entail_wit_9_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectanglesBounded row_l (n + 1) 4002000000000000)

noncomputable def solver_entail_wit_9_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (RectanglesBounded sum_l (n + 1) (4 * (Z.pow (10) (12))))

noncomputable def solver_entail_wit_9_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 3) raw_queries (0 : Int)) < (n + 1))

noncomputable def solver_entail_wit_9_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 1) raw_queries (0 : Int)) <= (Znth ((4 * i) + 3) raw_queries (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (1 <= (Znth ((4 * i) + 1) raw_queries (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 2) raw_queries (0 : Int)) < (n + 1))

noncomputable def solver_entail_wit_9_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth (4 * i) raw_queries (0 : Int)) <= (Znth ((4 * i) + 2) raw_queries (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (1 <= (Znth (4 * i) raw_queries (0 : Int)))

noncomputable def solver_entail_wit_9_split_goal_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 3) raw_queries (0 : Int)) = ((zquad_4 ((Znth i queries_data __default))) + 1))

noncomputable def solver_entail_wit_9_split_goal_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 2) raw_queries (0 : Int)) = ((zquad_3 ((Znth i queries_data __default))) + 1))

noncomputable def solver_entail_wit_9_split_goal_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth ((4 * i) + 1) raw_queries (0 : Int)) = ((zquad_2 ((Znth i queries_data __default))) + 1))

noncomputable def solver_entail_wit_9_split_goal_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((Znth (4 * i) raw_queries (0 : Int)) = ((zquad_1 ((Znth i queries_data __default))) + 1))

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.seg out (0 : Int) (i + 1) (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))))
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
|--
  EX sum_l_2 : (List Int), EX row_l_2 : (List Int), EX col_l_2 : (List Int), EX result_2 : (List Int),
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= q) ” &&
  “ (TablesReady matrix_data sum_l_2 row_l_2 col_l_2 n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result_2 (i + 1)) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) (i + 1) result_2)
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full sum (S * S) sum_l_2)
  ** (int64Array.full row (S * S) row_l_2)
  ** (int64Array.full col (S * S) col_l_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ (OutputPrefix matrix_data n queries_data (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))) (i + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (OutputPrefix matrix_data n queries_data (result ++ ((((((y2 - y1) + 1) * (retval_2 - (x1 * retval))) + retval_3) - ((y1 - 1) * retval)) :: (@List.nil Int))) (i + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.Spec  matrix_data n queries_data result_2) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full out q result_2)
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.Spec  matrix_data n queries_data result) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (q : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_lib.Spec  matrix_data n queries_data result)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 2000)) (PreH3 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH4 : (MatrixValuesBounded matrix_data n)) (PreH5 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH6 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH7 : (QueriesBounded queries_data n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH9 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH10 : (RawQueriesEncode queries_data raw_queries)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((n + 1) * (n + 1))) ” &&
  “ (((n + 1) * (n + 1)) = ((n + 1) * (n + 1))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n))) ” &&
  “ (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ”
  &&  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 2000)) (PreH4 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH5 : (MatrixValuesBounded matrix_data n)) (PreH6 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH7 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH8 : (QueriesBounded queries_data n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH10 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH11 : (RawQueriesEncode queries_data raw_queries)) ,
  (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((n + 1) * (n + 1))) ” &&
  “ (((n + 1) * (n + 1)) = ((n + 1) * (n + 1))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n))) ” &&
  “ (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ”
  &&  (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (retval ≠ (0 : Int))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH6 : (MatrixValuesBounded matrix_data n)) (PreH7 : (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000)) (PreH9 : (QueriesBounded queries_data n)) (PreH10 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n)))) (PreH11 : (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) (PreH12 : (RawQueriesEncode queries_data raw_queries)) ,
  (int64Array.full retval_2 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((n + 1) * (n + 1))) ” &&
  “ (((n + 1) * (n + 1)) = ((n + 1) * (n + 1))) ” &&
  “ (sizeof(INT64) = sizeof(INT64)) ” &&
  “ (retval_2 ≠ (0 : Int)) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (1 <= ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) <= 1000000) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength (((Int × Int) × Int) × Int)) (queries_data)))) -> ((((((0 : Int) <= (zquad_1 ((Znth i queries_data __default)))) ∧ ((zquad_1 ((Znth i queries_data __default))) <= (zquad_3 ((Znth i queries_data __default))))) ∧ ((zquad_3 ((Znth i queries_data __default))) < n)) ∧ (((0 : Int) <= (zquad_2 ((Znth i queries_data __default)))) ∧ ((zquad_2 ((Znth i queries_data __default))) <= (zquad_4 ((Znth i queries_data __default)))))) ∧ ((zquad_4 ((Znth i queries_data __default))) < n))) ” &&
  “ (q = ((@Zlength (((Int × Int) × Int) × Int)) (queries_data))) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ”
  &&  (int64Array.full retval_2 ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full retval ((n + 1) * (n + 1)) ((@repeat_Z Int) ((0 : Int)) (((n + 1) * (n + 1)))))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH2 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (S <= INT_MAX)) (PreH6 : (q <= INT_MAX)) (PreH7 : (S >= INT_MIN)) (PreH8 : (q >= INT_MIN)) (PreH9 : (j <= n)) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : (1 <= i)) (PreH22 : (i <= n)) (PreH23 : (1 <= j)) (PreH24 : (j <= (n + 1))) (PreH25 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((matrix + (((((i - 1) * n) + j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int))))
  ** (int64Array.missing_i matrix ((((i - 1) * n) + j) - 1) (0 : Int) (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((sum + ((((i * S) + j) - S) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - S) sum_l (0 : Int))))
  ** (int64Array.missing_i sum (((i * S) + j) - S) (0 : Int) (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((sum + ((((i * S) + j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - 1) sum_l (0 : Int))))
  ** (int64Array.missing_i sum (((i * S) + j) - 1) (0 : Int) (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((sum + (((((i * S) + j) - S) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int))))
  ** (int64Array.missing_i sum ((((i * S) + j) - S) - 1) (0 : Int) (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((sum + (((i * S) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i sum ((i * S) + j) (0 : Int) (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((row + ((((i * S) + j) - S) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - S) row_l (0 : Int))))
  ** (int64Array.missing_i row (((i * S) + j) - S) (0 : Int) (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((row + ((((i * S) + j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - 1) row_l (0 : Int))))
  ** (int64Array.missing_i row (((i * S) + j) - 1) (0 : Int) (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((row + (((((i * S) + j) - S) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((((i * S) + j) - S) - 1) row_l (0 : Int))))
  ** (int64Array.missing_i row ((((i * S) + j) - S) - 1) (0 : Int) (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((row + (((i * S) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i row ((i * S) + j) (0 : Int) (S * S) row_l)
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((col + ((((i * S) + j) - S) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - S) col_l (0 : Int))))
  ** (int64Array.missing_i col (((i * S) + j) - S) (0 : Int) (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((col + ((((i * S) + j) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((i * S) + j) - 1) col_l (0 : Int))))
  ** (int64Array.missing_i col (((i * S) + j) - 1) (0 : Int) (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((col + (((((i * S) + j) - S) - 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((((i * S) + j) - S) - 1) col_l (0 : Int))))
  ** (int64Array.missing_i col ((((i * S) + j) - S) - 1) (0 : Int) (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (S : Int) (cells : Int) (i : Int) (j : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : ((0 : Int) <= ((((i * S) + j) - S) - 1))) (PreH2 : (((((i * S) + j) - S) - 1) < cells)) (PreH3 : ((0 : Int) <= (((i * S) + j) - S))) (PreH4 : ((((i * S) + j) - S) < cells)) (PreH5 : ((0 : Int) <= (((i * S) + j) - 1))) (PreH6 : ((((i * S) + j) - 1) < cells)) (PreH7 : ((0 : Int) <= ((i * S) + j))) (PreH8 : (((i * S) + j) < cells)) (PreH9 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807)) (PreH10 : ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808))) (PreH11 : (j <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (i <= INT_MAX)) (PreH14 : (j >= INT_MIN)) (PreH15 : (n >= INT_MIN)) (PreH16 : (i >= INT_MIN)) (PreH17 : ((0 : Int) <= ((((i - 1) * n) + j) - 1))) (PreH18 : (((((i - 1) * n) + j) - 1) < (n * n))) (PreH19 : (cells <= UINT_MAX)) (PreH20 : (cells >= (0 : Int))) (PreH21 : (S <= INT_MAX)) (PreH22 : (q <= INT_MAX)) (PreH23 : (S >= INT_MIN)) (PreH24 : (q >= INT_MIN)) (PreH25 : (j <= n)) (PreH26 : (S = (n + 1))) (PreH27 : (cells = (S * S))) (PreH28 : (1 <= n)) (PreH29 : (n <= 2000)) (PreH30 : (1 <= q)) (PreH31 : (q <= 1000000)) (PreH32 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH33 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH34 : (MatrixValuesBounded matrix_data n)) (PreH35 : (QueriesBounded queries_data n)) (PreH36 : (RawQueriesEncode queries_data raw_queries)) (PreH37 : (1 <= i)) (PreH38 : (i <= n)) (PreH39 : (1 <= j)) (PreH40 : (j <= (n + 1))) (PreH41 : (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j))) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)
|--
  “ ((0 : Int) <= ((((i * S) + j) - S) - 1)) ” &&
  “ (((((i * S) + j) - S) - 1) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - S)) ” &&
  “ ((((i * S) + j) - S) < cells) ” &&
  “ ((0 : Int) <= (((i * S) + j) - 1)) ” &&
  “ ((((i * S) + j) - 1) < cells) ” &&
  “ ((0 : Int) <= ((i * S) + j)) ” &&
  “ (((i * S) + j) < cells) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) <= 9223372036854775807) ” &&
  “ ((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) >= (-9223372036854775808)) ” &&
  “ (j <= INT_MAX) ” &&
  “ (n <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (j >= INT_MIN) ” &&
  “ (n >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ ((0 : Int) <= ((((i - 1) * n) + j) - 1)) ” &&
  “ (((((i - 1) * n) + j) - 1) < (n * n)) ” &&
  “ (cells <= UINT_MAX) ” &&
  “ (cells >= (0 : Int)) ” &&
  “ (S <= INT_MAX) ” &&
  “ (q <= INT_MAX) ” &&
  “ (S >= INT_MIN) ” &&
  “ (q >= INT_MIN) ” &&
  “ (j <= n) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= j) ” &&
  “ (j <= (n + 1)) ” &&
  “ (PrefixTables matrix_data sum_l row_l col_l n S ((i * S) + j)) ”
  &&  (((col + (((i * S) + j) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i col ((i * S) + j) (0 : Int) (S * S) col_l)
  ** (int64Array.full row (S * S) ((@replace_Znth Int) (((i * S) + j)) ((((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) * i) + (Znth (((i * S) + j) - S) row_l (0 : Int))) + (Znth (((i * S) + j) - 1) row_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) row_l (0 : Int)))) (row_l)))
  ** (int64Array.full sum (S * S) ((@replace_Znth Int) (((i * S) + j)) (((((Znth ((((i - 1) * n) + j) - 1) matrix_data (0 : Int)) + (Znth (((i * S) + j) - S) sum_l (0 : Int))) + (Znth (((i * S) + j) - 1) sum_l (0 : Int))) - (Znth ((((i * S) + j) - S) - 1) sum_l (0 : Int)))) (sum_l)))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.undef_full out q)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i < q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (((queries + (((4 * i) + 3) * sizeof(INT)))) # Int |-> ((Znth ((4 * i) + 3) raw_queries (0 : Int))))
  ** (intArray.missing_i queries ((4 * i) + 3) (0 : Int) (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i < q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (((queries + (((4 * i) + 2) * sizeof(INT)))) # Int |-> ((Znth ((4 * i) + 2) raw_queries (0 : Int))))
  ** (intArray.missing_i queries ((4 * i) + 2) (0 : Int) (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i < q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (((queries + (((4 * i) + 1) * sizeof(INT)))) # Int |-> ((Znth ((4 * i) + 1) raw_queries (0 : Int))))
  ** (intArray.missing_i queries ((4 * i) + 1) (0 : Int) (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i < q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i < q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (((queries + ((4 * i) * sizeof(INT)))) # Int |-> ((Znth (4 * i) raw_queries (0 : Int))))
  ** (intArray.missing_i queries (4 * i) (0 : Int) (4 * q) raw_queries)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_21_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= 4002000000000000)) (PreH4 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= (4 * (Z.pow (10) (12))))) (PreH7 : (S = (n + 1))) (PreH8 : (cells = (S * S))) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1000000)) (PreH13 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH14 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH15 : (MatrixValuesBounded matrix_data n)) (PreH16 : (QueriesBounded queries_data n)) (PreH17 : (RawQueriesEncode queries_data raw_queries)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < q)) (PreH20 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH21 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH22 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH23 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH24 : (1 <= x1)) (PreH25 : (x1 <= x2)) (PreH26 : (x2 < S)) (PreH27 : (1 <= y1)) (PreH28 : (y1 <= y2)) (PreH29 : (y2 < S)) (PreH30 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH31 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH32 : (RectanglesBounded row_l S 4002000000000000)) (PreH33 : (RectanglesBounded col_l S 4002000000000000)) (PreH34 : (RectIntermediatesSafe sum_l S)) (PreH35 : (RectIntermediatesSafe row_l S)) (PreH36 : (RectIntermediatesSafe col_l S)) (PreH37 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH38 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "cs" ) )) # Int64 |->_)
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (col_l)) = ((n + 1) * (n + 1))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval_2 <= 9223372036854775807)) (PreH3 : (retval >= (-9223372036854775808))) (PreH4 : (retval_2 >= (-9223372036854775808))) (PreH5 : (cells <= UINT_MAX)) (PreH6 : (cells >= (0 : Int))) (PreH7 : (y2 <= INT_MAX)) (PreH8 : (x2 <= INT_MAX)) (PreH9 : (y1 <= INT_MAX)) (PreH10 : (x1 <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (S <= INT_MAX)) (PreH13 : (q <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (y2 >= INT_MIN)) (PreH16 : (x2 >= INT_MIN)) (PreH17 : (y1 >= INT_MIN)) (PreH18 : (x1 >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (S >= INT_MIN)) (PreH21 : (q >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH24 : ((0 : Int) <= retval_2)) (PreH25 : (retval_2 <= 4002000000000000)) (PreH26 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH27 : ((0 : Int) <= retval)) (PreH28 : (retval <= (4 * (Z.pow (10) (12))))) (PreH29 : (S = (n + 1))) (PreH30 : (cells = (S * S))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= q)) (PreH34 : (q <= 1000000)) (PreH35 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH36 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH37 : (MatrixValuesBounded matrix_data n)) (PreH38 : (QueriesBounded queries_data n)) (PreH39 : (RawQueriesEncode queries_data raw_queries)) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < q)) (PreH42 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH43 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH44 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH45 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH46 : (1 <= x1)) (PreH47 : (x1 <= x2)) (PreH48 : (x2 < S)) (PreH49 : (1 <= y1)) (PreH50 : (y1 <= y2)) (PreH51 : (y2 < S)) (PreH52 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH53 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH54 : (RectanglesBounded row_l S 4002000000000000)) (PreH55 : (RectanglesBounded col_l S 4002000000000000)) (PreH56 : (RectIntermediatesSafe sum_l S)) (PreH57 : (RectIntermediatesSafe row_l S)) (PreH58 : (RectIntermediatesSafe col_l S)) (PreH59 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH60 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "cs" ) )) # Int64 |->_)
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (col_l)) = ((n + 1) * (n + 1))) ”
)

noncomputable def solver_partial_solve_wit_21_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval_2 <= 9223372036854775807)) (PreH3 : (retval >= (-9223372036854775808))) (PreH4 : (retval_2 >= (-9223372036854775808))) (PreH5 : (cells <= UINT_MAX)) (PreH6 : (cells >= (0 : Int))) (PreH7 : (y2 <= INT_MAX)) (PreH8 : (x2 <= INT_MAX)) (PreH9 : (y1 <= INT_MAX)) (PreH10 : (x1 <= INT_MAX)) (PreH11 : (i <= INT_MAX)) (PreH12 : (S <= INT_MAX)) (PreH13 : (q <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (y2 >= INT_MIN)) (PreH16 : (x2 >= INT_MIN)) (PreH17 : (y1 >= INT_MIN)) (PreH18 : (x1 >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (S >= INT_MIN)) (PreH21 : (q >= INT_MIN)) (PreH22 : (n >= INT_MIN)) (PreH23 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH24 : ((0 : Int) <= retval_2)) (PreH25 : (retval_2 <= 4002000000000000)) (PreH26 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH27 : ((0 : Int) <= retval)) (PreH28 : (retval <= (4 * (Z.pow (10) (12))))) (PreH29 : (S = (n + 1))) (PreH30 : (cells = (S * S))) (PreH31 : (1 <= n)) (PreH32 : (n <= 2000)) (PreH33 : (1 <= q)) (PreH34 : (q <= 1000000)) (PreH35 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH36 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH37 : (MatrixValuesBounded matrix_data n)) (PreH38 : (QueriesBounded queries_data n)) (PreH39 : (RawQueriesEncode queries_data raw_queries)) (PreH40 : ((0 : Int) <= i)) (PreH41 : (i < q)) (PreH42 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH43 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH44 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH45 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH46 : (1 <= x1)) (PreH47 : (x1 <= x2)) (PreH48 : (x2 < S)) (PreH49 : (1 <= y1)) (PreH50 : (y1 <= y2)) (PreH51 : (y2 < S)) (PreH52 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH53 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH54 : (RectanglesBounded row_l S 4002000000000000)) (PreH55 : (RectanglesBounded col_l S 4002000000000000)) (PreH56 : (RectIntermediatesSafe sum_l S)) (PreH57 : (RectIntermediatesSafe row_l S)) (PreH58 : (RectIntermediatesSafe col_l S)) (PreH59 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH60 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "cs" ) )) # Int64 |->_)
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "rs" ) )) # Int64 |-> (retval_2))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (col_l)) = ((n + 1) * (n + 1))) ”

noncomputable def solver_partial_solve_wit_21_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_2)) (PreH3 : (retval_2 <= 4002000000000000)) (PreH4 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval)) (PreH6 : (retval <= (4 * (Z.pow (10) (12))))) (PreH7 : (S = (n + 1))) (PreH8 : (cells = (S * S))) (PreH9 : (1 <= n)) (PreH10 : (n <= 2000)) (PreH11 : (1 <= q)) (PreH12 : (q <= 1000000)) (PreH13 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH14 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH15 : (MatrixValuesBounded matrix_data n)) (PreH16 : (QueriesBounded queries_data n)) (PreH17 : (RawQueriesEncode queries_data raw_queries)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i < q)) (PreH20 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH21 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH22 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH23 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH24 : (1 <= x1)) (PreH25 : (x1 <= x2)) (PreH26 : (x2 < S)) (PreH27 : (1 <= y1)) (PreH28 : (y1 <= y2)) (PreH29 : (y2 < S)) (PreH30 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH31 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH32 : (RectanglesBounded row_l S 4002000000000000)) (PreH33 : (RectanglesBounded col_l S 4002000000000000)) (PreH34 : (RectIntermediatesSafe sum_l S)) (PreH35 : (RectIntermediatesSafe row_l S)) (PreH36 : (RectIntermediatesSafe col_l S)) (PreH37 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH38 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (2 <= S) ” &&
  “ (S <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ ((0 : Int) <= 4002000000000000) ” &&
  “ (4002000000000000 <= 4002000000000000) ” &&
  “ (((@Zlength Int) (col_l)) = (S * S)) ” &&
  “ (RectanglesBounded col_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe col_l S) ” &&
  “ (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 4002000000000000) ” &&
  “ (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= (4 * (Z.pow (10) (12)))) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (RectanglesBounded sum_l S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l S 4002000000000000) ” &&
  “ (RectanglesBounded col_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l S) ” &&
  “ (RectIntermediatesSafe row_l S) ” &&
  “ (RectIntermediatesSafe col_l S) ” &&
  “ (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_21_pure (programVariables := programVariables) -> solver_partial_solve_wit_21_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_22_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= (4 * (Z.pow (10) (12))))) (PreH4 : (S = (n + 1))) (PreH5 : (cells = (S * S))) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 1000000)) (PreH10 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH11 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH12 : (MatrixValuesBounded matrix_data n)) (PreH13 : (QueriesBounded queries_data n)) (PreH14 : (RawQueriesEncode queries_data raw_queries)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < q)) (PreH17 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH18 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH19 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH20 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH21 : (1 <= x1)) (PreH22 : (x1 <= x2)) (PreH23 : (x2 < S)) (PreH24 : (1 <= y1)) (PreH25 : (y1 <= y2)) (PreH26 : (y2 < S)) (PreH27 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH28 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH29 : (RectanglesBounded row_l S 4002000000000000)) (PreH30 : (RectanglesBounded col_l S 4002000000000000)) (PreH31 : (RectIntermediatesSafe sum_l S)) (PreH32 : (RectIntermediatesSafe row_l S)) (PreH33 : (RectIntermediatesSafe col_l S)) (PreH34 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH35 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "rs" ) )) # Int64 |->_)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (row_l)) = ((n + 1) * (n + 1))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval >= (-9223372036854775808))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (y2 <= INT_MAX)) (PreH6 : (x2 <= INT_MAX)) (PreH7 : (y1 <= INT_MAX)) (PreH8 : (x1 <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (S <= INT_MAX)) (PreH11 : (q <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (S >= INT_MIN)) (PreH19 : (q >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH22 : ((0 : Int) <= retval)) (PreH23 : (retval <= (4 * (Z.pow (10) (12))))) (PreH24 : (S = (n + 1))) (PreH25 : (cells = (S * S))) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= q)) (PreH29 : (q <= 1000000)) (PreH30 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH31 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH32 : (MatrixValuesBounded matrix_data n)) (PreH33 : (QueriesBounded queries_data n)) (PreH34 : (RawQueriesEncode queries_data raw_queries)) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < q)) (PreH37 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH38 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH39 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH40 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH41 : (1 <= x1)) (PreH42 : (x1 <= x2)) (PreH43 : (x2 < S)) (PreH44 : (1 <= y1)) (PreH45 : (y1 <= y2)) (PreH46 : (y2 < S)) (PreH47 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH48 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH49 : (RectanglesBounded row_l S 4002000000000000)) (PreH50 : (RectanglesBounded col_l S 4002000000000000)) (PreH51 : (RectIntermediatesSafe sum_l S)) (PreH52 : (RectIntermediatesSafe row_l S)) (PreH53 : (RectIntermediatesSafe col_l S)) (PreH54 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH55 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "rs" ) )) # Int64 |->_)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (row_l)) = ((n + 1) * (n + 1))) ”
)

noncomputable def solver_partial_solve_wit_22_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval <= 9223372036854775807)) (PreH2 : (retval >= (-9223372036854775808))) (PreH3 : (cells <= UINT_MAX)) (PreH4 : (cells >= (0 : Int))) (PreH5 : (y2 <= INT_MAX)) (PreH6 : (x2 <= INT_MAX)) (PreH7 : (y1 <= INT_MAX)) (PreH8 : (x1 <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (S <= INT_MAX)) (PreH11 : (q <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (y2 >= INT_MIN)) (PreH14 : (x2 >= INT_MIN)) (PreH15 : (y1 >= INT_MIN)) (PreH16 : (x1 >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (S >= INT_MIN)) (PreH19 : (q >= INT_MIN)) (PreH20 : (n >= INT_MIN)) (PreH21 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH22 : ((0 : Int) <= retval)) (PreH23 : (retval <= (4 * (Z.pow (10) (12))))) (PreH24 : (S = (n + 1))) (PreH25 : (cells = (S * S))) (PreH26 : (1 <= n)) (PreH27 : (n <= 2000)) (PreH28 : (1 <= q)) (PreH29 : (q <= 1000000)) (PreH30 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH31 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH32 : (MatrixValuesBounded matrix_data n)) (PreH33 : (QueriesBounded queries_data n)) (PreH34 : (RawQueriesEncode queries_data raw_queries)) (PreH35 : ((0 : Int) <= i)) (PreH36 : (i < q)) (PreH37 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH38 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH39 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH40 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH41 : (1 <= x1)) (PreH42 : (x1 <= x2)) (PreH43 : (x2 < S)) (PreH44 : (1 <= y1)) (PreH45 : (y1 <= y2)) (PreH46 : (y2 < S)) (PreH47 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH48 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH49 : (RectanglesBounded row_l S 4002000000000000)) (PreH50 : (RectanglesBounded col_l S 4002000000000000)) (PreH51 : (RectIntermediatesSafe sum_l S)) (PreH52 : (RectIntermediatesSafe row_l S)) (PreH53 : (RectIntermediatesSafe col_l S)) (PreH54 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH55 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "rs" ) )) # Int64 |->_)
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "sm" ) )) # Int64 |-> (retval))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (row_l)) = ((n + 1) * (n + 1))) ”

noncomputable def solver_partial_solve_wit_22_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval)) (PreH3 : (retval <= (4 * (Z.pow (10) (12))))) (PreH4 : (S = (n + 1))) (PreH5 : (cells = (S * S))) (PreH6 : (1 <= n)) (PreH7 : (n <= 2000)) (PreH8 : (1 <= q)) (PreH9 : (q <= 1000000)) (PreH10 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH11 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH12 : (MatrixValuesBounded matrix_data n)) (PreH13 : (QueriesBounded queries_data n)) (PreH14 : (RawQueriesEncode queries_data raw_queries)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < q)) (PreH17 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH18 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH19 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH20 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH21 : (1 <= x1)) (PreH22 : (x1 <= x2)) (PreH23 : (x2 < S)) (PreH24 : (1 <= y1)) (PreH25 : (y1 <= y2)) (PreH26 : (y2 < S)) (PreH27 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH28 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH29 : (RectanglesBounded row_l S 4002000000000000)) (PreH30 : (RectanglesBounded col_l S 4002000000000000)) (PreH31 : (RectIntermediatesSafe sum_l S)) (PreH32 : (RectIntermediatesSafe row_l S)) (PreH33 : (RectIntermediatesSafe col_l S)) (PreH34 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH35 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (2 <= S) ” &&
  “ (S <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ ((0 : Int) <= 4002000000000000) ” &&
  “ (4002000000000000 <= 4002000000000000) ” &&
  “ (((@Zlength Int) (row_l)) = (S * S)) ” &&
  “ (RectanglesBounded row_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe row_l S) ” &&
  “ (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= (4 * (Z.pow (10) (12)))) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (RectanglesBounded sum_l S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l S 4002000000000000) ” &&
  “ (RectanglesBounded col_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l S) ” &&
  “ (RectIntermediatesSafe row_l S) ” &&
  “ (RectIntermediatesSafe col_l S) ” &&
  “ (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_22_pure (programVariables := programVariables) -> solver_partial_solve_wit_22_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_23_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < q)) (PreH14 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH15 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH16 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH17 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH18 : (1 <= x1)) (PreH19 : (x1 <= x2)) (PreH20 : (x2 < S)) (PreH21 : (1 <= y1)) (PreH22 : (y1 <= y2)) (PreH23 : (y2 < S)) (PreH24 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH25 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH26 : (RectanglesBounded row_l S 4002000000000000)) (PreH27 : (RectanglesBounded col_l S 4002000000000000)) (PreH28 : (RectIntermediatesSafe sum_l S)) (PreH29 : (RectIntermediatesSafe row_l S)) (PreH30 : (RectIntermediatesSafe col_l S)) (PreH31 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH32 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (sum_l)) = ((n + 1) * (n + 1))) ” &&
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ” &&
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ”
) ∨
(
forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (y2 <= INT_MAX)) (PreH4 : (x2 <= INT_MAX)) (PreH5 : (y1 <= INT_MAX)) (PreH6 : (x1 <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (S <= INT_MAX)) (PreH9 : (q <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (y2 >= INT_MIN)) (PreH12 : (x2 >= INT_MIN)) (PreH13 : (y1 >= INT_MIN)) (PreH14 : (x1 >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (S >= INT_MIN)) (PreH17 : (q >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (S = (n + 1))) (PreH20 : (cells = (S * S))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : (1 <= q)) (PreH24 : (q <= 1000000)) (PreH25 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH26 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH27 : (MatrixValuesBounded matrix_data n)) (PreH28 : (QueriesBounded queries_data n)) (PreH29 : (RawQueriesEncode queries_data raw_queries)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < q)) (PreH32 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH33 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH34 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH35 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH36 : (1 <= x1)) (PreH37 : (x1 <= x2)) (PreH38 : (x2 < S)) (PreH39 : (1 <= y1)) (PreH40 : (y1 <= y2)) (PreH41 : (y2 < S)) (PreH42 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH43 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH44 : (RectanglesBounded row_l S 4002000000000000)) (PreH45 : (RectanglesBounded col_l S 4002000000000000)) (PreH46 : (RectIntermediatesSafe sum_l S)) (PreH47 : (RectIntermediatesSafe row_l S)) (PreH48 : (RectIntermediatesSafe col_l S)) (PreH49 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH50 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ” &&
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ” &&
  “ (((@Zlength Int) (sum_l)) = ((n + 1) * (n + 1))) ”
)

noncomputable def solver_partial_solve_wit_23_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (y2 <= INT_MAX)) (PreH4 : (x2 <= INT_MAX)) (PreH5 : (y1 <= INT_MAX)) (PreH6 : (x1 <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (S <= INT_MAX)) (PreH9 : (q <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (y2 >= INT_MIN)) (PreH12 : (x2 >= INT_MIN)) (PreH13 : (y1 >= INT_MIN)) (PreH14 : (x1 >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (S >= INT_MIN)) (PreH17 : (q >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (S = (n + 1))) (PreH20 : (cells = (S * S))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : (1 <= q)) (PreH24 : (q <= 1000000)) (PreH25 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH26 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH27 : (MatrixValuesBounded matrix_data n)) (PreH28 : (QueriesBounded queries_data n)) (PreH29 : (RawQueriesEncode queries_data raw_queries)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < q)) (PreH32 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH33 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH34 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH35 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH36 : (1 <= x1)) (PreH37 : (x1 <= x2)) (PreH38 : (x2 < S)) (PreH39 : (1 <= y1)) (PreH40 : (y1 <= y2)) (PreH41 : (y2 < S)) (PreH42 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH43 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH44 : (RectanglesBounded row_l S 4002000000000000)) (PreH45 : (RectanglesBounded col_l S 4002000000000000)) (PreH46 : (RectIntermediatesSafe sum_l S)) (PreH47 : (RectIntermediatesSafe row_l S)) (PreH48 : (RectIntermediatesSafe col_l S)) (PreH49 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH50 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ”

noncomputable def solver_partial_solve_wit_23_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (y2 <= INT_MAX)) (PreH4 : (x2 <= INT_MAX)) (PreH5 : (y1 <= INT_MAX)) (PreH6 : (x1 <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (S <= INT_MAX)) (PreH9 : (q <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (y2 >= INT_MIN)) (PreH12 : (x2 >= INT_MIN)) (PreH13 : (y1 >= INT_MIN)) (PreH14 : (x1 >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (S >= INT_MIN)) (PreH17 : (q >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (S = (n + 1))) (PreH20 : (cells = (S * S))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : (1 <= q)) (PreH24 : (q <= 1000000)) (PreH25 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH26 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH27 : (MatrixValuesBounded matrix_data n)) (PreH28 : (QueriesBounded queries_data n)) (PreH29 : (RawQueriesEncode queries_data raw_queries)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < q)) (PreH32 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH33 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH34 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH35 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH36 : (1 <= x1)) (PreH37 : (x1 <= x2)) (PreH38 : (x2 < S)) (PreH39 : (1 <= y1)) (PreH40 : (y1 <= y2)) (PreH41 : (y2 < S)) (PreH42 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH43 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH44 : (RectanglesBounded row_l S 4002000000000000)) (PreH45 : (RectanglesBounded col_l S 4002000000000000)) (PreH46 : (RectIntermediatesSafe sum_l S)) (PreH47 : (RectIntermediatesSafe row_l S)) (PreH48 : (RectIntermediatesSafe col_l S)) (PreH49 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH50 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ”

noncomputable def solver_partial_solve_wit_23_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (cells <= UINT_MAX)) (PreH2 : (cells >= (0 : Int))) (PreH3 : (y2 <= INT_MAX)) (PreH4 : (x2 <= INT_MAX)) (PreH5 : (y1 <= INT_MAX)) (PreH6 : (x1 <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (S <= INT_MAX)) (PreH9 : (q <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (y2 >= INT_MIN)) (PreH12 : (x2 >= INT_MIN)) (PreH13 : (y1 >= INT_MIN)) (PreH14 : (x1 >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (S >= INT_MIN)) (PreH17 : (q >= INT_MIN)) (PreH18 : (n >= INT_MIN)) (PreH19 : (S = (n + 1))) (PreH20 : (cells = (S * S))) (PreH21 : (1 <= n)) (PreH22 : (n <= 2000)) (PreH23 : (1 <= q)) (PreH24 : (q <= 1000000)) (PreH25 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH26 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH27 : (MatrixValuesBounded matrix_data n)) (PreH28 : (QueriesBounded queries_data n)) (PreH29 : (RawQueriesEncode queries_data raw_queries)) (PreH30 : ((0 : Int) <= i)) (PreH31 : (i < q)) (PreH32 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH33 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH34 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH35 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH36 : (1 <= x1)) (PreH37 : (x1 <= x2)) (PreH38 : (x2 < S)) (PreH39 : (1 <= y1)) (PreH40 : (y1 <= y2)) (PreH41 : (y2 < S)) (PreH42 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH43 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH44 : (RectanglesBounded row_l S 4002000000000000)) (PreH45 : (RectanglesBounded col_l S 4002000000000000)) (PreH46 : (RectIntermediatesSafe sum_l S)) (PreH47 : (RectIntermediatesSafe row_l S)) (PreH48 : (RectIntermediatesSafe col_l S)) (PreH49 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH50 : (OutputPrefix matrix_data n queries_data result i)) ,
  ((( &( "sm" ) )) # Int64 |->_)
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "q" ) )) # Int |-> (q))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "S" ) )) # Int |-> (S))
  ** ((( &( "cells" ) )) # UInt |-> (cells))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "x1" ) )) # Int |-> (x1))
  ** ((( &( "y1" ) )) # Int |-> (y1))
  ** ((( &( "x2" ) )) # Int |-> (x2))
  ** ((( &( "y2" ) )) # Int |-> (y2))
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** ((( &( "sum" ) )) # Ptr |-> (sum))
  ** (int64Array.full sum (S * S) sum_l)
  ** ((( &( "row" ) )) # Ptr |-> (row))
  ** (int64Array.full row (S * S) row_l)
  ** ((( &( "col" ) )) # Ptr |-> (col))
  ** (int64Array.full col (S * S) col_l)
|--
  “ (((@Zlength Int) (sum_l)) = ((n + 1) * (n + 1))) ”

noncomputable def solver_partial_solve_wit_23_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (S = (n + 1))) (PreH2 : (cells = (S * S))) (PreH3 : (1 <= n)) (PreH4 : (n <= 2000)) (PreH5 : (1 <= q)) (PreH6 : (q <= 1000000)) (PreH7 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH8 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH9 : (MatrixValuesBounded matrix_data n)) (PreH10 : (QueriesBounded queries_data n)) (PreH11 : (RawQueriesEncode queries_data raw_queries)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < q)) (PreH14 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH15 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH16 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH17 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH18 : (1 <= x1)) (PreH19 : (x1 <= x2)) (PreH20 : (x2 < S)) (PreH21 : (1 <= y1)) (PreH22 : (y1 <= y2)) (PreH23 : (y2 < S)) (PreH24 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH25 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH26 : (RectanglesBounded row_l S 4002000000000000)) (PreH27 : (RectanglesBounded col_l S 4002000000000000)) (PreH28 : (RectIntermediatesSafe sum_l S)) (PreH29 : (RectIntermediatesSafe row_l S)) (PreH30 : (RectIntermediatesSafe col_l S)) (PreH31 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH32 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (2 <= S) ” &&
  “ (S <= 2001) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ ((0 : Int) <= (4 * (Z.pow (10) (12)))) ” &&
  “ ((4 * (Z.pow (10) (12))) <= 4002000000000000) ” &&
  “ (((@Zlength Int) (sum_l)) = (S * S)) ” &&
  “ (RectanglesBounded sum_l S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectIntermediatesSafe sum_l S) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (RectanglesBounded sum_l S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l S 4002000000000000) ” &&
  “ (RectanglesBounded col_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l S) ” &&
  “ (RectIntermediatesSafe row_l S) ” &&
  “ (RectIntermediatesSafe col_l S) ” &&
  “ (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_23_pure (programVariables := programVariables) -> solver_partial_solve_wit_23_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (x1 : Int) (y1 : Int) (x2 : Int) (y2 : Int) (sum : Int) (row : Int) (col : Int) (retval : Int) (retval_2 : Int) (retval_3 : Int) ,
forall (__default : (((Int × Int) × Int) × Int)),
forall (PreH1 : (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2)))) (PreH2 : ((0 : Int) <= retval_3)) (PreH3 : (retval_3 <= 4002000000000000)) (PreH4 : (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2)))) (PreH5 : ((0 : Int) <= retval_2)) (PreH6 : (retval_2 <= 4002000000000000)) (PreH7 : (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2)))) (PreH8 : ((0 : Int) <= retval)) (PreH9 : (retval <= (4 * (Z.pow (10) (12))))) (PreH10 : (S = (n + 1))) (PreH11 : (cells = (S * S))) (PreH12 : (1 <= n)) (PreH13 : (n <= 2000)) (PreH14 : (1 <= q)) (PreH15 : (q <= 1000000)) (PreH16 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH17 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH18 : (MatrixValuesBounded matrix_data n)) (PreH19 : (QueriesBounded queries_data n)) (PreH20 : (RawQueriesEncode queries_data raw_queries)) (PreH21 : ((0 : Int) <= i)) (PreH22 : (i < q)) (PreH23 : (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1))) (PreH24 : (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1))) (PreH25 : (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1))) (PreH26 : (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1))) (PreH27 : (1 <= x1)) (PreH28 : (x1 <= x2)) (PreH29 : (x2 < S)) (PreH30 : (1 <= y1)) (PreH31 : (y1 <= y2)) (PreH32 : (y2 < S)) (PreH33 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH34 : (RectanglesBounded sum_l S (4 * (Z.pow (10) (12))))) (PreH35 : (RectanglesBounded row_l S 4002000000000000)) (PreH36 : (RectanglesBounded col_l S 4002000000000000)) (PreH37 : (RectIntermediatesSafe sum_l S)) (PreH38 : (RectIntermediatesSafe row_l S)) (PreH39 : (RectIntermediatesSafe col_l S)) (PreH40 : (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2)) (PreH41 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
|--
  “ (retval_3 = (RectLookup (col_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval_3) ” &&
  “ (retval_3 <= 4002000000000000) ” &&
  “ (retval_2 = (RectLookup (row_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval_2) ” &&
  “ (retval_2 <= 4002000000000000) ” &&
  “ (retval = (RectLookup (sum_l) (S) (x1) (y1) (x2) (y2))) ” &&
  “ ((0 : Int) <= retval) ” &&
  “ (retval <= (4 * (Z.pow (10) (12)))) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < q) ” &&
  “ (x1 = ((zquad_1 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y1 = ((zquad_2 ((Znth i queries_data __default))) + 1)) ” &&
  “ (x2 = ((zquad_3 ((Znth i queries_data __default))) + 1)) ” &&
  “ (y2 = ((zquad_4 ((Znth i queries_data __default))) + 1)) ” &&
  “ (1 <= x1) ” &&
  “ (x1 <= x2) ” &&
  “ (x2 < S) ” &&
  “ (1 <= y1) ” &&
  “ (y1 <= y2) ” &&
  “ (y2 < S) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (RectanglesBounded sum_l S (4 * (Z.pow (10) (12)))) ” &&
  “ (RectanglesBounded row_l S 4002000000000000) ” &&
  “ (RectanglesBounded col_l S 4002000000000000) ” &&
  “ (RectIntermediatesSafe sum_l S) ” &&
  “ (RectIntermediatesSafe row_l S) ” &&
  “ (RectIntermediatesSafe col_l S) ” &&
  “ (QueryArithmeticSafe sum_l row_l col_l S x1 y1 x2 y2) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (((out + (i * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg out (i + 1) q)
  ** (int64Array.full col (S * S) col_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (sum : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.undef_seg out i q)
  ** (int64Array.full sum (S * S) sum_l)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i >= q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full sum ((n + 1) * (n + 1)) sum_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (row : Int) (col : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.full row (S * S) row_l)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i >= q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full row ((n + 1) * (n + 1)) row_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.full col (S * S) col_l)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (matrix_data : (List Int)) (queries_data : (List (((Int × Int) × Int) × Int))) (raw_queries : (List Int)) (n : Int) (matrix : Int) (q : Int) (queries : Int) (out : Int) (sum_l : (List Int)) (row_l : (List Int)) (col_l : (List Int)) (result : (List Int)) (S : Int) (cells : Int) (i : Int) (col : Int) ,
forall (PreH1 : (i >= q)) (PreH2 : (S = (n + 1))) (PreH3 : (cells = (S * S))) (PreH4 : (1 <= n)) (PreH5 : (n <= 2000)) (PreH6 : (1 <= q)) (PreH7 : (q <= 1000000)) (PreH8 : (((@Zlength Int) (matrix_data)) = (n * n))) (PreH9 : (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q)) (PreH10 : (MatrixValuesBounded matrix_data n)) (PreH11 : (QueriesBounded queries_data n)) (PreH12 : (RawQueriesEncode queries_data raw_queries)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= q)) (PreH15 : (TablesReady matrix_data sum_l row_l col_l n S)) (PreH16 : (OutputPrefix matrix_data n queries_data result i)) ,
  (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)
  ** (int64Array.full col (S * S) col_l)
|--
  “ (i >= q) ” &&
  “ (S = (n + 1)) ” &&
  “ (cells = (S * S)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 2000) ” &&
  “ (1 <= q) ” &&
  “ (q <= 1000000) ” &&
  “ (((@Zlength Int) (matrix_data)) = (n * n)) ” &&
  “ (((@Zlength (((Int × Int) × Int) × Int)) (queries_data)) = q) ” &&
  “ (MatrixValuesBounded matrix_data n) ” &&
  “ (QueriesBounded queries_data n) ” &&
  “ (RawQueriesEncode queries_data raw_queries) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= q) ” &&
  “ (TablesReady matrix_data sum_l row_l col_l n S) ” &&
  “ (OutputPrefix matrix_data n queries_data result i) ”
  &&  (int64Array.full col ((n + 1) * (n + 1)) col_l)
  ** (int64Array.full matrix (n * n) matrix_data)
  ** (intArray.full queries (4 * q) raw_queries)
  ** (int64Array.seg out (0 : Int) i result)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_rect_safety_wit_2 : rect_safety_wit_2 (programVariables := programVariables)
  proof_of_rect_safety_wit_3 : rect_safety_wit_3 (programVariables := programVariables)
  proof_of_rect_safety_wit_4 : rect_safety_wit_4 (programVariables := programVariables)
  proof_of_rect_safety_wit_5 : rect_safety_wit_5 (programVariables := programVariables)
  proof_of_rect_safety_wit_7 : rect_safety_wit_7 (programVariables := programVariables)
  proof_of_rect_safety_wit_8 : rect_safety_wit_8 (programVariables := programVariables)
  proof_of_rect_safety_wit_9 : rect_safety_wit_9 (programVariables := programVariables)
  proof_of_rect_safety_wit_11 : rect_safety_wit_11 (programVariables := programVariables)
  proof_of_rect_safety_wit_12 : rect_safety_wit_12 (programVariables := programVariables)
  proof_of_rect_safety_wit_13 : rect_safety_wit_13 (programVariables := programVariables)
  proof_of_rect_safety_wit_14 : rect_safety_wit_14 (programVariables := programVariables)
  proof_of_rect_safety_wit_15 : rect_safety_wit_15 (programVariables := programVariables)
  proof_of_rect_safety_wit_16 : rect_safety_wit_16 (programVariables := programVariables)
  proof_of_rect_safety_wit_17 : rect_safety_wit_17 (programVariables := programVariables)
  proof_of_rect_safety_wit_18 : rect_safety_wit_18 (programVariables := programVariables)
  proof_of_rect_safety_wit_19 : rect_safety_wit_19 (programVariables := programVariables)
  proof_of_rect_partial_solve_wit_1 : rect_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_rect_partial_solve_wit_2 : rect_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_rect_partial_solve_wit_3 : rect_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_rect_partial_solve_wit_4 : rect_partial_solve_wit_4 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_57 : solver_safety_wit_57 (programVariables := programVariables)
  proof_of_solver_safety_wit_58 : solver_safety_wit_58 (programVariables := programVariables)
  proof_of_solver_safety_wit_59 : solver_safety_wit_59 (programVariables := programVariables)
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
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_rect_safety_wit_1 : rect_safety_wit_1 (programVariables := programVariables)
  proof_of_rect_safety_wit_6 : rect_safety_wit_6 (programVariables := programVariables)
  proof_of_rect_safety_wit_10 : rect_safety_wit_10 (programVariables := programVariables)
  proof_of_rect_entail_wit_1 : rect_entail_wit_1 (programVariables := programVariables)
  proof_of_rect_return_wit_1 : rect_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_safety_wit_54 : solver_safety_wit_54 (programVariables := programVariables)
  proof_of_solver_safety_wit_55 : solver_safety_wit_55 (programVariables := programVariables)
  proof_of_solver_safety_wit_56 : solver_safety_wit_56 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21_pure : solver_partial_solve_wit_21_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22_pure : solver_partial_solve_wit_22_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P071_2044H_hard_demon_problem_goal
