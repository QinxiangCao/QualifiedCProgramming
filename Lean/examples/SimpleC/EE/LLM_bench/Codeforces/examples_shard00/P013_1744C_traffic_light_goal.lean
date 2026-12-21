import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_lib

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P013_1744C_traffic_light_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 114)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_2_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 121)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_3_green [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (lights)))) (PreH2 : (1 <= ((@Zlength Int) (lights)))) (PreH3 : (((@Zlength Int) (lights)) <= 200000)) (PreH4 : (c = 103)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_4_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_5_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_6_green [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_7_green [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_9_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def solver_safety_wit_11_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "next_green" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (((2 * n) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) - 1)) ”

noncomputable def solver_safety_wit_15_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_16_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_17_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (((2 * n) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * n) - 1)) ”

noncomputable def solver_safety_wit_19_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((2 * n) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * n)) ”

noncomputable def solver_safety_wit_20_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_21_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "next_green" ) )) # Int |-> ((-1)))
  ** ((( &( "ans" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Char |-> (c))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (n_2 = ((@Zlength Int) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 114)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c_2 lights)) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2))) (PreH13 : (TrafficScanState c_2 lights i ans next_green)) (PreH14 : (c ≠ 103)) (PreH15 : (n = ((@Zlength Int) (lights)))) (PreH16 : (1 <= ((@Zlength Int) (lights)))) (PreH17 : (((@Zlength Int) (lights)) <= 200000)) (PreH18 : (c = 114)) (PreH19 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH20 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_23_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (n_2 = ((@Zlength Int) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 121)) (PreH5 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH6 : (Pre c_2 lights)) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2))) (PreH9 : ((0 : Int) <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2))) (PreH13 : (TrafficScanState c_2 lights i ans next_green)) (PreH14 : (c ≠ 103)) (PreH15 : (n = ((@Zlength Int) (lights)))) (PreH16 : (1 <= ((@Zlength Int) (lights)))) (PreH17 : (((@Zlength Int) (lights)) <= 200000)) (PreH18 : (c = 121)) (PreH19 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH20 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_24_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  ((( &( "ch" ) )) # Char |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i ≠ (INT_MIN)) ∨ (n_2 ≠ (-1))) ” &&
  “ (n_2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_25_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  ((( &( "ch" ) )) # Char |->_)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i ≠ (INT_MIN)) ∨ (n_2 ≠ (-1))) ” &&
  “ (n_2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_26_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_27_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (103 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 103) ”

noncomputable def solver_safety_wit_28_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_29_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_30_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_31_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_32_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_33_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "ch" ) )) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((next_green - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (next_green - i)) ”

noncomputable def solver_safety_wit_34_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_35_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_36_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_37_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> ((next_green - i)))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_39_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_40_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_41_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_42_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_43_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_44_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_45_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_46_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_47_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_48_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_49_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_50_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_51_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_52_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_53_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_54_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_55_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_56_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def solver_safety_wit_57_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ” &&
  “ ((-1) <= ((2 * n) - 1)) ” &&
  “ (((2 * n) - 1) < (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < (2 * n)) ” &&
  “ (TrafficScanState c lights ((2 * n) - 1) (0 : Int) (-1)) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights ((2 * n) - 1) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (TrafficScanState 114 lights ((2 * n) - 1) (0 : Int) (-1))

noncomputable def solver_entail_wit_2_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ” &&
  “ ((-1) <= ((2 * n) - 1)) ” &&
  “ (((2 * n) - 1) < (2 * n)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((-1) <= (-1)) ” &&
  “ ((-1) < (2 * n)) ” &&
  “ (TrafficScanState c lights ((2 * n) - 1) (0 : Int) (-1)) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights ((2 * n) - 1) (0 : Int) (-1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (TrafficScanState 121 lights ((2 * n) - 1) (0 : Int) (-1))

noncomputable def solver_entail_wit_3_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ ((Z.rem i n_2) < n_2) ” &&
  “ ((0 : Int) <= (Z.rem i n_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((Z.rem i n_2) < n_2)

noncomputable def solver_entail_wit_3_red_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((0 : Int) <= (Z.rem i n_2))

noncomputable def solver_entail_wit_4_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "n" ) )) # Int |-> (n_2))
  ** ((( &( "c" ) )) # Char |-> (c_2))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** ((( &( "next_green" ) )) # Int |-> (next_green))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ ((Z.rem i n_2) < n_2) ” &&
  “ ((0 : Int) <= (Z.rem i n_2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((Z.rem i n_2) < n_2)

noncomputable def solver_entail_wit_4_yellow_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  ((0 : Int) <= (Z.rem i n_2))

noncomputable def solver_entail_wit_5_1_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= (next_green - i)) ” &&
  “ ((next_green - i) <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) (next_green - i) next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) (next_green - i) next_green) ” &&
  “ ((next_green - i) <= n_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_1_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) (next_green - i) next_green)

noncomputable def solver_entail_wit_5_1_red_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  ((next_green - i) <= n_2)

noncomputable def solver_entail_wit_5_2_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_2_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_5_3_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_3_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans i)

noncomputable def solver_entail_wit_5_4_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_4_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans i)

noncomputable def solver_entail_wit_5_5_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_5_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_5_6_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_5_6_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 114 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_1_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= (next_green - i)) ” &&
  “ ((next_green - i) <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) (next_green - i) next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) (next_green - i) next_green) ” &&
  “ ((next_green - i) <= n_2) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_1_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) (next_green - i) next_green)

noncomputable def solver_entail_wit_6_1_yellow_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) > ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  ((next_green - i) <= n_2)

noncomputable def solver_entail_wit_6_2_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_2_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_3_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_3_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH4 : ((0 : Int) <= (Z.rem i n_2))) (PreH5 : ((Z.rem i n_2) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= (0 : Int))) (PreH11 : (n_2 = ((@Zlength Int) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH16 : (Pre c_2 lights)) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2))) (PreH19 : ((0 : Int) <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2))) (PreH23 : (TrafficScanState c_2 lights i ans next_green)) (PreH24 : (c ≠ 103)) (PreH25 : (n = ((@Zlength Int) (lights)))) (PreH26 : (1 <= ((@Zlength Int) (lights)))) (PreH27 : (((@Zlength Int) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH30 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans i)

noncomputable def solver_entail_wit_6_4_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans i) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans i) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_4_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans i)

noncomputable def solver_entail_wit_6_5_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_5_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i >= n_2)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH3 : ((0 : Int) <= (Z.rem i n_2))) (PreH4 : ((Z.rem i n_2) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= (0 : Int))) (PreH10 : (n_2 = ((@Zlength Int) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH15 : (Pre c_2 lights)) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2))) (PreH18 : ((0 : Int) <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2))) (PreH22 : (TrafficScanState c_2 lights i ans next_green)) (PreH23 : (c ≠ 103)) (PreH24 : (n = ((@Zlength Int) (lights)))) (PreH25 : (1 <= ((@Zlength Int) (lights)))) (PreH26 : (((@Zlength Int) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH29 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_entail_wit_6_6_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights (i - 1) ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1) ans next_green) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_6_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((next_green - i) <= ans)) (PreH2 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 103)) (PreH5 : ((0 : Int) <= (Z.rem i n_2))) (PreH6 : ((Z.rem i n_2) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= (0 : Int))) (PreH12 : (n_2 = ((@Zlength Int) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH17 : (Pre c_2 lights)) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2))) (PreH20 : ((0 : Int) <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2))) (PreH24 : (TrafficScanState c_2 lights i ans next_green)) (PreH25 : (c ≠ 103)) (PreH26 : (n = ((@Zlength Int) (lights)))) (PreH27 : (1 <= ((@Zlength Int) (lights)))) (PreH28 : (((@Zlength Int) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH31 : (Pre c lights)) ,
  (TrafficScanState 121 lights (i - 1) ans next_green)

noncomputable def solver_return_wit_1_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights ans) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 114 lights ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_red_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (Spec 114 lights ans)

noncomputable def solver_return_wit_2_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights ans) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 121 lights ans) ”
  &&  emp
)

noncomputable def solver_return_wit_2_yellow_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (n_2 = ((@Zlength Int) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c_2 lights)) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2))) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2))) (PreH14 : (TrafficScanState c_2 lights i ans next_green)) (PreH15 : (c ≠ 103)) (PreH16 : (n = ((@Zlength Int) (lights)))) (PreH17 : (1 <= ((@Zlength Int) (lights)))) (PreH18 : (((@Zlength Int) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH21 : (Pre c lights)) ,
  (Spec 121 lights ans)

noncomputable def solver_return_wit_3_green [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ (Spec c lights (0 : Int)) ”
  &&  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
) ∨
(
forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  TT && emp 
|--
  “ (Spec 103 lights (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_green_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Int) (lights)))) (PreH3 : (1 <= ((@Zlength Int) (lights)))) (PreH4 : (((@Zlength Int) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH7 : (Pre c lights)) ,
  (Spec 103 lights (0 : Int))

noncomputable def solver_partial_solve_wit_1_red [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 114) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (((s + ((Z.rem i n_2) * sizeof(CHAR)))) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (Z.rem i n_2) (0 : Int) (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)

noncomputable def solver_partial_solve_wit_2_yellow [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (lights : (List Int)) (s : Int) (n : Int) (c : Int) (n_2 : Int) (c_2 : Int) (i : Int) (ans : Int) (next_green : Int) ,
forall (PreH1 : ((0 : Int) <= (Z.rem i n_2))) (PreH2 : ((Z.rem i n_2) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= (0 : Int))) (PreH8 : (n_2 = ((@Zlength Int) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH13 : (Pre c_2 lights)) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2))) (PreH20 : (TrafficScanState c_2 lights i ans next_green)) (PreH21 : (c ≠ 103)) (PreH22 : (n = ((@Zlength Int) (lights)))) (PreH23 : (1 <= ((@Zlength Int) (lights)))) (PreH24 : (((@Zlength Int) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103)))) (PreH27 : (Pre c lights)) ,
  (charArray.full s (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)
|--
  “ ((0 : Int) <= (Z.rem i n_2)) ” &&
  “ ((Z.rem i n_2) < n_2) ” &&
  “ (next_green <= INT_MAX) ” &&
  “ (ans <= INT_MAX) ” &&
  “ (next_green >= INT_MIN) ” &&
  “ (ans >= INT_MIN) ” &&
  “ (i >= (0 : Int)) ” &&
  “ (n_2 = ((@Zlength Int) (lights))) ” &&
  “ (1 <= n_2) ” &&
  “ (n_2 <= 200000) ” &&
  “ (c_2 = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < n_2)) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c_2 lights) ” &&
  “ ((-1) <= i) ” &&
  “ (i < (2 * n_2)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans <= n_2) ” &&
  “ ((-1) <= next_green) ” &&
  “ (next_green < (2 * n_2)) ” &&
  “ (TrafficScanState c_2 lights i ans next_green) ” &&
  “ (c ≠ 103) ” &&
  “ (n = ((@Zlength Int) (lights))) ” &&
  “ (1 <= ((@Zlength Int) (lights))) ” &&
  “ (((@Zlength Int) (lights)) <= 200000) ” &&
  “ (c = 121) ” &&
  “ forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (lights)))) -> ((((Znth idx lights (0 : Int)) = 114) ∨ ((Znth idx lights (0 : Int)) = 121)) ∨ ((Znth idx lights (0 : Int)) = 103))) ” &&
  “ (Pre c lights) ”
  &&  (((s + ((Z.rem i n_2) * sizeof(CHAR)))) # Char |-> ((Znth (Z.rem i n_2) (lights ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (Z.rem i n_2) (0 : Int) (n + 1) (lights ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (n + 1) 200005)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1_red : solver_safety_wit_1_red (programVariables := programVariables)
  proof_of_solver_safety_wit_2_yellow : solver_safety_wit_2_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_3_green : solver_safety_wit_3_green (programVariables := programVariables)
  proof_of_solver_safety_wit_4_red : solver_safety_wit_4_red (programVariables := programVariables)
  proof_of_solver_safety_wit_5_yellow : solver_safety_wit_5_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_6_green : solver_safety_wit_6_green (programVariables := programVariables)
  proof_of_solver_safety_wit_7_green : solver_safety_wit_7_green (programVariables := programVariables)
  proof_of_solver_safety_wit_8_red : solver_safety_wit_8_red (programVariables := programVariables)
  proof_of_solver_safety_wit_9_red : solver_safety_wit_9_red (programVariables := programVariables)
  proof_of_solver_safety_wit_10_yellow : solver_safety_wit_10_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_11_yellow : solver_safety_wit_11_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_12_red : solver_safety_wit_12_red (programVariables := programVariables)
  proof_of_solver_safety_wit_13_yellow : solver_safety_wit_13_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_14_red : solver_safety_wit_14_red (programVariables := programVariables)
  proof_of_solver_safety_wit_15_red : solver_safety_wit_15_red (programVariables := programVariables)
  proof_of_solver_safety_wit_16_red : solver_safety_wit_16_red (programVariables := programVariables)
  proof_of_solver_safety_wit_17_red : solver_safety_wit_17_red (programVariables := programVariables)
  proof_of_solver_safety_wit_18_yellow : solver_safety_wit_18_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_19_yellow : solver_safety_wit_19_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_20_yellow : solver_safety_wit_20_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_21_yellow : solver_safety_wit_21_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_22_red : solver_safety_wit_22_red (programVariables := programVariables)
  proof_of_solver_safety_wit_23_yellow : solver_safety_wit_23_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_24_red : solver_safety_wit_24_red (programVariables := programVariables)
  proof_of_solver_safety_wit_25_yellow : solver_safety_wit_25_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_26_red : solver_safety_wit_26_red (programVariables := programVariables)
  proof_of_solver_safety_wit_27_yellow : solver_safety_wit_27_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_28_yellow : solver_safety_wit_28_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_29_red : solver_safety_wit_29_red (programVariables := programVariables)
  proof_of_solver_safety_wit_30_red : solver_safety_wit_30_red (programVariables := programVariables)
  proof_of_solver_safety_wit_31_yellow : solver_safety_wit_31_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_32_red : solver_safety_wit_32_red (programVariables := programVariables)
  proof_of_solver_safety_wit_33_yellow : solver_safety_wit_33_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_34_red : solver_safety_wit_34_red (programVariables := programVariables)
  proof_of_solver_safety_wit_35_red : solver_safety_wit_35_red (programVariables := programVariables)
  proof_of_solver_safety_wit_36_yellow : solver_safety_wit_36_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_37_yellow : solver_safety_wit_37_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_38_yellow : solver_safety_wit_38_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_39_yellow : solver_safety_wit_39_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_40_red : solver_safety_wit_40_red (programVariables := programVariables)
  proof_of_solver_safety_wit_41_red : solver_safety_wit_41_red (programVariables := programVariables)
  proof_of_solver_safety_wit_42_yellow : solver_safety_wit_42_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_43_yellow : solver_safety_wit_43_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_44_red : solver_safety_wit_44_red (programVariables := programVariables)
  proof_of_solver_safety_wit_45_red : solver_safety_wit_45_red (programVariables := programVariables)
  proof_of_solver_safety_wit_46_red : solver_safety_wit_46_red (programVariables := programVariables)
  proof_of_solver_safety_wit_47_red : solver_safety_wit_47_red (programVariables := programVariables)
  proof_of_solver_safety_wit_48_yellow : solver_safety_wit_48_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_49_yellow : solver_safety_wit_49_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_50_red : solver_safety_wit_50_red (programVariables := programVariables)
  proof_of_solver_safety_wit_51_red : solver_safety_wit_51_red (programVariables := programVariables)
  proof_of_solver_safety_wit_52_yellow : solver_safety_wit_52_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_53_yellow : solver_safety_wit_53_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_54_red : solver_safety_wit_54_red (programVariables := programVariables)
  proof_of_solver_safety_wit_55_red : solver_safety_wit_55_red (programVariables := programVariables)
  proof_of_solver_safety_wit_56_yellow : solver_safety_wit_56_yellow (programVariables := programVariables)
  proof_of_solver_safety_wit_57_yellow : solver_safety_wit_57_yellow (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_red : solver_partial_solve_wit_1_red (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2_yellow : solver_partial_solve_wit_2_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_1_red : solver_entail_wit_1_red (programVariables := programVariables)
  proof_of_solver_entail_wit_2_yellow : solver_entail_wit_2_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_3_red : solver_entail_wit_3_red (programVariables := programVariables)
  proof_of_solver_entail_wit_4_yellow : solver_entail_wit_4_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1_red : solver_entail_wit_5_1_red (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2_red : solver_entail_wit_5_2_red (programVariables := programVariables)
  proof_of_solver_entail_wit_5_3_red : solver_entail_wit_5_3_red (programVariables := programVariables)
  proof_of_solver_entail_wit_5_4_red : solver_entail_wit_5_4_red (programVariables := programVariables)
  proof_of_solver_entail_wit_5_5_red : solver_entail_wit_5_5_red (programVariables := programVariables)
  proof_of_solver_entail_wit_5_6_red : solver_entail_wit_5_6_red (programVariables := programVariables)
  proof_of_solver_entail_wit_6_1_yellow : solver_entail_wit_6_1_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_6_2_yellow : solver_entail_wit_6_2_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_6_3_yellow : solver_entail_wit_6_3_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_6_4_yellow : solver_entail_wit_6_4_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_6_5_yellow : solver_entail_wit_6_5_yellow (programVariables := programVariables)
  proof_of_solver_entail_wit_6_6_yellow : solver_entail_wit_6_6_yellow (programVariables := programVariables)
  proof_of_solver_return_wit_1_red : solver_return_wit_1_red (programVariables := programVariables)
  proof_of_solver_return_wit_2_yellow : solver_return_wit_2_yellow (programVariables := programVariables)
  proof_of_solver_return_wit_3_green : solver_return_wit_3_green (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_goal
