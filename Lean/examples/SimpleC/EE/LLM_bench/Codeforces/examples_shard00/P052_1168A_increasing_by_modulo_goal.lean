import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P052_1168A_increasing_by_modulo_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  ((( &( "last" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "last" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i values (0 : Int)) + x)) ”

noncomputable def feasible_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i values (0 : Int)) + x)) ”

noncomputable def feasible_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "wrapped" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((((Znth i values (0 : Int)) + x) ≠ (INT_MIN)) ∨ (mv ≠ (-1))) ” &&
  “ (mv ≠ (0 : Int)) ”

noncomputable def feasible_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "wrapped" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i values (0 : Int)) + x)) ”

noncomputable def feasible_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> ((Znth i values (0 : Int))))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "last" ) )) # Int |-> (last))
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (0 : Int) (0 : Int)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) ,
forall (PreH1 : (1 <= mv)) (PreH2 : (mv <= 300000)) (PreH3 : (1 <= nv)) (PreH4 : (nv <= 300000)) (PreH5 : ((0 : Int) <= x)) (PreH6 : (x < mv)) (PreH7 : (((@Zlength Int) (values)) = nv)) (PreH8 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) ,
  (GreedyPrefixState mv values x (0 : Int) (0 : Int))

noncomputable def feasible_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int)))

noncomputable def feasible_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (GreedyPrefixState mv values x (i + 1) last)

noncomputable def feasible_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int))) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (GreedyPrefixState mv values x (i + 1) (Znth i values (0 : Int)))

noncomputable def feasible_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) <= last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (GreedyPrefixState mv values x (i + 1) last)

noncomputable def feasible_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (GreedyPrefixState mv values x (i + 1) last) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) >= last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (GreedyPrefixState mv values x (i + 1) last)

noncomputable def feasible_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ ((1 ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  emp
)

noncomputable def feasible_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i >= nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  ((1 ≠ (0 : Int)) ↔ (Feasible mv values x))

noncomputable def feasible_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
) ∨
(
forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  TT && emp 
|--
  “ (((0 : Int) ≠ (0 : Int)) ↔ (Feasible mv values x)) ”
  &&  emp
)

noncomputable def feasible_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (((0 : Int) ≠ (0 : Int)) ↔ (Feasible mv values x))

noncomputable def feasible_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (i < nv)) (PreH2 : (1 <= mv)) (PreH3 : (mv <= 300000)) (PreH4 : (1 <= nv)) (PreH5 : (nv <= 300000)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x < mv)) (PreH8 : (((@Zlength Int) (values)) = nv)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= nv)) (PreH11 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH12 : (GreedyPrefixState mv values x i last)) ,
  ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
  ** (intArray.full arr nv values)
|--
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) < mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) < mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) >= last)) (PreH2 : (((Znth i values (0 : Int)) + x) < mv)) (PreH3 : (i < nv)) (PreH4 : (1 <= mv)) (PreH5 : (mv <= 300000)) (PreH6 : (1 <= nv)) (PreH7 : (nv <= 300000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < mv)) (PreH10 : (((@Zlength Int) (values)) = nv)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= nv)) (PreH13 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH14 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) >= last) ” &&
  “ (((Znth i values (0 : Int)) + x) < mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Znth i values (0 : Int)) > last)) (PreH2 : (((Znth i values (0 : Int)) + x) >= last)) (PreH3 : (((Znth i values (0 : Int)) + x) < mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((Znth i values (0 : Int)) > last) ” &&
  “ (((Znth i values (0 : Int)) + x) >= last) ” &&
  “ (((Znth i values (0 : Int)) + x) < mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) >= mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH2 : (i < nv)) (PreH3 : (1 <= mv)) (PreH4 : (mv <= 300000)) (PreH5 : (1 <= nv)) (PreH6 : (nv <= 300000)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x < mv)) (PreH9 : (((@Zlength Int) (values)) = nv)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= nv)) (PreH12 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH13 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ (((Znth i values (0 : Int)) + x) >= mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def feasible_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (nv : Int) (mv : Int) (arr : Int) (values : (List Int)) (x : Int) (i : Int) (last : Int) ,
forall (PreH1 : ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last)) (PreH2 : ((Znth i values (0 : Int)) > last)) (PreH3 : (((Znth i values (0 : Int)) + x) >= mv)) (PreH4 : (i < nv)) (PreH5 : (1 <= mv)) (PreH6 : (mv <= 300000)) (PreH7 : (1 <= nv)) (PreH8 : (nv <= 300000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < mv)) (PreH11 : (((@Zlength Int) (values)) = nv)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= nv)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv)))) (PreH15 : (GreedyPrefixState mv values x i last)) ,
  (intArray.full arr nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))
|--
  “ ((Z.rem ((Znth i values (0 : Int)) + x) mv) < last) ” &&
  “ ((Znth i values (0 : Int)) > last) ” &&
  “ (((Znth i values (0 : Int)) + x) >= mv) ” &&
  “ (i < nv) ” &&
  “ (1 <= mv) ” &&
  “ (mv <= 300000) ” &&
  “ (1 <= nv) ” &&
  “ (nv <= 300000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < mv) ” &&
  “ (((@Zlength Int) (values)) = nv) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= nv) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nv)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < mv))) ” &&
  “ (GreedyPrefixState mv values x i last) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) nv values)
  ** ((( &( "n" ) )) # Int |-> (nv))
  ** ((( &( "m" ) )) # Int |-> (mv))
  ** ((( &( "a" ) )) # Ptr |-> (arr))

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((mm - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mm - 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (((lo + hi) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((lo + hi) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + hi)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”
)

noncomputable def solver_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (((Z.quot (lo + hi) 2) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) - 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”
)

noncomputable def solver_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (((Z.quot (lo + hi) 2) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ ((INT_MIN) <= ((Z.quot (lo + hi) 2) + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
  ** ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= modulus) ” &&
  “ ((-1) <= (mm - 1)) ” &&
  “ ((mm - 1) < modulus) ” &&
  “ ((0 : Int) <= ((mm - 1) + 1)) ” &&
  “ ((0 : Int) <= (mm - 1)) ” &&
  “ ((mm - 1) < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values (0 : Int) (mm - 1) (mm - 1)) ”
  &&  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  TT && emp 
|--
  “ (SearchState modulus values (0 : Int) (modulus - 1) (modulus - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) ,
forall (PreH1 : (1 <= modulus)) (PreH2 : (modulus <= 300000)) (PreH3 : (1 <= ((@Zlength Int) (values)))) (PreH4 : (((@Zlength Int) (values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH6 : (nn = ((@Zlength Int) (values)))) (PreH7 : (mm = modulus)) ,
  (SearchState modulus values (0 : Int) (modulus - 1) (modulus - 1))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= modulus) ” &&
  “ ((-1) <= ((Z.quot (lo + hi) 2) - 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) < modulus) ” &&
  “ (lo <= (((Z.quot (lo + hi) 2) - 1) + 1)) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values lo ((Z.quot (lo + hi) 2) - 1) (Z.quot (lo + hi) 2)) ”
  &&  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState modulus values lo ((Z.quot (lo + hi) 2) - 1) (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ (lo <= (((Z.quot (lo + hi) 2) - 1) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) - 1) < modulus) ” &&
  “ ((-1) <= ((Z.quot (lo + hi) 2) - 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  (SearchState modulus values lo ((Z.quot (lo + hi) 2) - 1) (Z.quot (lo + hi) 2))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((Z.quot (lo + hi) 2) < modulus)

noncomputable def solver_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((0 : Int) <= (Z.quot (lo + hi) 2))

noncomputable def solver_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  (lo <= (((Z.quot (lo + hi) 2) - 1) + 1))

noncomputable def solver_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  (((Z.quot (lo + hi) 2) - 1) < modulus)

noncomputable def solver_entail_wit_2_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval ≠ (0 : Int))) ,
  ((-1) <= ((Z.quot (lo + hi) 2) - 1))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)
|--
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= modulus) ” &&
  “ ((-1) <= hi) ” &&
  “ (hi < modulus) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (hi + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values ((Z.quot (lo + hi) 2) + 1) hi ans) ”
  &&  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  TT && emp 
|--
  “ (SearchState modulus values ((Z.quot (lo + hi) 2) + 1) hi ans) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= (hi + 1)) ” &&
  “ (((Z.quot (lo + hi) 2) + 1) <= modulus) ” &&
  “ ((0 : Int) <= ((Z.quot (lo + hi) 2) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  (SearchState modulus values ((Z.quot (lo + hi) 2) + 1) hi ans)

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  (((Z.quot (lo + hi) 2) + 1) <= (hi + 1))

noncomputable def solver_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  (((Z.quot (lo + hi) 2) + 1) <= modulus)

noncomputable def solver_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval ≠ (0 : Int)) ↔ (Feasible modulus values (Z.quot (lo + hi) 2)))) (PreH4 : (lo <= hi)) (PreH5 : (nn = ((@Zlength Int) (values)))) (PreH6 : (mm = modulus)) (PreH7 : (1 <= modulus)) (PreH8 : (modulus <= 300000)) (PreH9 : (1 <= ((@Zlength Int) (values)))) (PreH10 : (((@Zlength Int) (values)) <= 300000)) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= modulus)) (PreH13 : ((-1) <= hi)) (PreH14 : (hi < modulus)) (PreH15 : (lo <= (hi + 1))) (PreH16 : ((0 : Int) <= ans)) (PreH17 : (ans < modulus)) (PreH18 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH19 : (SearchState modulus values lo hi ans)) (PreH20 : (retval = (0 : Int))) ,
  ((0 : Int) <= ((Z.quot (lo + hi) 2) + 1))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.Spec  modulus values ans) ”
  &&  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.Spec  modulus values ans) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo > hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_lib.Spec  modulus values ans)

noncomputable def solver_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ”
) ∨
(
forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (mm <= INT_MAX)) (PreH5 : (nn <= INT_MAX)) (PreH6 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (mm >= INT_MIN)) (PreH11 : (nn >= INT_MIN)) (PreH12 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH13 : (lo <= hi)) (PreH14 : (nn = ((@Zlength Int) (values)))) (PreH15 : (mm = modulus)) (PreH16 : (1 <= modulus)) (PreH17 : (modulus <= 300000)) (PreH18 : (1 <= ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (values)) <= 300000)) (PreH20 : ((0 : Int) <= lo)) (PreH21 : (lo <= modulus)) (PreH22 : ((-1) <= hi)) (PreH23 : (hi < modulus)) (PreH24 : (lo <= (hi + 1))) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans < modulus)) (PreH27 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH28 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ”
)

noncomputable def solver_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (mm <= INT_MAX)) (PreH5 : (nn <= INT_MAX)) (PreH6 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (mm >= INT_MIN)) (PreH11 : (nn >= INT_MIN)) (PreH12 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH13 : (lo <= hi)) (PreH14 : (nn = ((@Zlength Int) (values)))) (PreH15 : (mm = modulus)) (PreH16 : (1 <= modulus)) (PreH17 : (modulus <= 300000)) (PreH18 : (1 <= ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (values)) <= 300000)) (PreH20 : ((0 : Int) <= lo)) (PreH21 : (lo <= modulus)) (PreH22 : ((-1) <= hi)) (PreH23 : (hi < modulus)) (PreH24 : (lo <= (hi + 1))) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans < modulus)) (PreH27 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH28 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ”

noncomputable def solver_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (ans <= INT_MAX)) (PreH2 : (hi <= INT_MAX)) (PreH3 : (lo <= INT_MAX)) (PreH4 : (mm <= INT_MAX)) (PreH5 : (nn <= INT_MAX)) (PreH6 : ((Z.quot (lo + hi) 2) <= INT_MAX)) (PreH7 : (ans >= INT_MIN)) (PreH8 : (hi >= INT_MIN)) (PreH9 : (lo >= INT_MIN)) (PreH10 : (mm >= INT_MIN)) (PreH11 : (nn >= INT_MIN)) (PreH12 : ((Z.quot (lo + hi) 2) >= INT_MIN)) (PreH13 : (lo <= hi)) (PreH14 : (nn = ((@Zlength Int) (values)))) (PreH15 : (mm = modulus)) (PreH16 : (1 <= modulus)) (PreH17 : (modulus <= 300000)) (PreH18 : (1 <= ((@Zlength Int) (values)))) (PreH19 : (((@Zlength Int) (values)) <= 300000)) (PreH20 : ((0 : Int) <= lo)) (PreH21 : (lo <= modulus)) (PreH22 : ((-1) <= hi)) (PreH23 : (hi < modulus)) (PreH24 : (lo <= (hi + 1))) (PreH25 : ((0 : Int) <= ans)) (PreH26 : (ans < modulus)) (PreH27 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH28 : (SearchState modulus values lo hi ans)) ,
  ((( &( "mid" ) )) # Int |-> ((Z.quot (lo + hi) 2)))
  ** ((( &( "nn" ) )) # Int |-> (nn))
  ** ((( &( "mm" ) )) # Int |-> (mm))
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ ((Z.quot (lo + hi) 2) < modulus) ”

noncomputable def solver_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (modulus : Int) (values : (List Int)) (nn : Int) (mm : Int) (input : Int) (lo : Int) (hi : Int) (ans : Int) ,
forall (PreH1 : (lo <= hi)) (PreH2 : (nn = ((@Zlength Int) (values)))) (PreH3 : (mm = modulus)) (PreH4 : (1 <= modulus)) (PreH5 : (modulus <= 300000)) (PreH6 : (1 <= ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (values)) <= 300000)) (PreH8 : ((0 : Int) <= lo)) (PreH9 : (lo <= modulus)) (PreH10 : ((-1) <= hi)) (PreH11 : (hi < modulus)) (PreH12 : (lo <= (hi + 1))) (PreH13 : ((0 : Int) <= ans)) (PreH14 : (ans < modulus)) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus)))) (PreH16 : (SearchState modulus values lo hi ans)) ,
  (intArray.full input nn values)
  ** ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (mm))
  ** ((( &( "a" ) )) # Ptr |-> (input))
|--
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= nn) ” &&
  “ (nn <= 300000) ” &&
  “ ((0 : Int) <= (Z.quot (lo + hi) 2)) ” &&
  “ ((Z.quot (lo + hi) 2) < modulus) ” &&
  “ (((@Zlength Int) (values)) = nn) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < nn)) -> (((0 : Int) <= (Znth j values (0 : Int))) ∧ ((Znth j values (0 : Int)) < modulus))) ” &&
  “ (lo <= hi) ” &&
  “ (nn = ((@Zlength Int) (values))) ” &&
  “ (mm = modulus) ” &&
  “ (1 <= modulus) ” &&
  “ (modulus <= 300000) ” &&
  “ (1 <= ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (values)) <= 300000) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= modulus) ” &&
  “ ((-1) <= hi) ” &&
  “ (hi < modulus) ” &&
  “ (lo <= (hi + 1)) ” &&
  “ ((0 : Int) <= ans) ” &&
  “ (ans < modulus) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) < modulus))) ” &&
  “ (SearchState modulus values lo hi ans) ”
  &&  ((( &( "n" ) )) # Int |-> (nn))
  ** ((( &( "m" ) )) # Int |-> (modulus))
  ** ((( &( "a" ) )) # Ptr |-> (input))
  ** (intArray.full input nn values)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_1_pure (programVariables := programVariables) -> solver_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_feasible_safety_wit_1 : feasible_safety_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_2 : feasible_safety_wit_2 (programVariables := programVariables)
  proof_of_feasible_safety_wit_3 : feasible_safety_wit_3 (programVariables := programVariables)
  proof_of_feasible_safety_wit_4 : feasible_safety_wit_4 (programVariables := programVariables)
  proof_of_feasible_safety_wit_5 : feasible_safety_wit_5 (programVariables := programVariables)
  proof_of_feasible_safety_wit_6 : feasible_safety_wit_6 (programVariables := programVariables)
  proof_of_feasible_safety_wit_7 : feasible_safety_wit_7 (programVariables := programVariables)
  proof_of_feasible_safety_wit_8 : feasible_safety_wit_8 (programVariables := programVariables)
  proof_of_feasible_safety_wit_9 : feasible_safety_wit_9 (programVariables := programVariables)
  proof_of_feasible_safety_wit_10 : feasible_safety_wit_10 (programVariables := programVariables)
  proof_of_feasible_safety_wit_11 : feasible_safety_wit_11 (programVariables := programVariables)
  proof_of_feasible_safety_wit_12 : feasible_safety_wit_12 (programVariables := programVariables)
  proof_of_feasible_safety_wit_13 : feasible_safety_wit_13 (programVariables := programVariables)
  proof_of_feasible_safety_wit_14 : feasible_safety_wit_14 (programVariables := programVariables)
  proof_of_feasible_safety_wit_15 : feasible_safety_wit_15 (programVariables := programVariables)
  proof_of_feasible_safety_wit_16 : feasible_safety_wit_16 (programVariables := programVariables)
  proof_of_feasible_safety_wit_17 : feasible_safety_wit_17 (programVariables := programVariables)
  proof_of_feasible_safety_wit_18 : feasible_safety_wit_18 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_1 : feasible_entail_wit_2_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_2 : feasible_entail_wit_2_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_3 : feasible_entail_wit_2_3 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_4 : feasible_entail_wit_2_4 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2_5 : feasible_entail_wit_2_5 (programVariables := programVariables)
  proof_of_feasible_return_wit_1 : feasible_return_wit_1 (programVariables := programVariables)
  proof_of_feasible_return_wit_2 : feasible_return_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P052_1168A_increasing_by_modulo_goal
