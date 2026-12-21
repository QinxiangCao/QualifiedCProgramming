import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_lib

import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P020_433A_kitahara_harukis_gift_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i weights (0 : Int)) = 100) ∨ ((Znth i weights (0 : Int)) = 200)))) (PreH4 : (n = ((@Zlength Int) (weights)))) ,
  ((( &( "total" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full w n weights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i weights (0 : Int)) = 100) ∨ ((Znth i weights (0 : Int)) = 200)))) (PreH4 : (n = ((@Zlength Int) (weights)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "total" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full w n weights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + (Z.quot (Znth i weights (0 : Int)) 100))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> ((total + (Z.quot (Znth i weights (0 : Int)) 100))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Z.quot (Znth i weights (0 : Int)) 100))) ”
) ∨
(
forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (total + (Z.quot (Znth i weights (0 : Int)) 100))) ”
)

noncomputable def solver_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= INT_MAX) ”

noncomputable def solver_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ ((INT_MIN) <= (total + (Z.quot (Znth i weights (0 : Int)) 100))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ (((Znth i weights (0 : Int)) ≠ (INT_MIN)) ∨ (100 ≠ (-1))) ” &&
  “ (100 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "total" ) )) # Int |-> (total))
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
|--
  “ ((total ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total)) (PreH8 : (Spec weights (0 : Int))) (PreH9 : (SolverReturnBridge (0 : Int) (0 : Int))) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH10 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH10 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : (ReachTable weights (0 : Int) total reach_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (intArray.full w n weights)
  ** ((( &( "u" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (((Znth i weights (0 : Int)) ≠ (INT_MIN)) ∨ (100 ≠ (-1))) ” &&
  “ (100 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (intArray.full w n weights)
  ** ((( &( "u" ) )) # Int |->_)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (100 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 100) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ ((s - u) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s - u)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 reach_l)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 ((@replace_Znth Int) (s) (1) (reach_l)))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
|--
  “ ((s - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s - 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 ((@replace_Znth Int) (s) (1) (reach_l)))
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 reach_l)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
|--
  “ ((s - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s - 1)) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 reach_l)
  ** ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray.full w n weights)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1) total reach_l)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1) total reach_l)) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : ((0 : Int) <= (Z.quot total 2))) (PreH9 : ((Z.quot total 2) < 205)) (PreH10 : (PrefixUnitTotal weights n total)) (PreH11 : (ReachTable weights n total reach_l)) (PreH12 : (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))) (PreH13 : (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ ((total ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : ((0 : Int) <= (Z.quot total 2))) (PreH9 : ((Z.quot total 2) < 205)) (PreH10 : (PrefixUnitTotal weights n total)) (PreH11 : (ReachTable weights n total reach_l)) (PreH12 : (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))) (PreH13 : (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))) ,
  ((( &( "w" ) )) # Ptr |-> (w))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "total" ) )) # Int |-> (total))
  ** (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i weights (0 : Int)) = 100) ∨ ((Znth i weights (0 : Int)) = 200)))) (PreH4 : (n = ((@Zlength Int) (weights)))) ,
  (intArray.full w n weights)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (2 * (0 : Int))) ” &&
  “ (PrefixUnitTotal weights (0 : Int) (0 : Int)) ”
  &&  (intArray.full w n weights)
) ∨
(
forall (weights : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i weights (0 : Int)) = 100) ∨ ((Znth i weights (0 : Int)) = 200)))) (PreH4 : (n = ((@Zlength Int) (weights)))) ,
  TT && emp 
|--
  “ (PrefixUnitTotal weights (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i weights (0 : Int)) = 100) ∨ ((Znth i weights (0 : Int)) = 200)))) (PreH4 : (n = ((@Zlength Int) (weights)))) ,
  (PrefixUnitTotal weights (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (total + (Z.quot (Znth i weights (0 : Int)) 100))) ” &&
  “ ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= (2 * (i + 1))) ” &&
  “ (PrefixUnitTotal weights (i + 1) (total + (Z.quot (Znth i weights (0 : Int)) 100))) ”
  &&  (intArray.full w n weights)
) ∨
(
forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  TT && emp 
|--
  “ (PrefixUnitTotal weights (i + 1) (total + (Z.quot (Znth i weights (0 : Int)) 100))) ” &&
  “ ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= (2 * (i + 1))) ” &&
  “ ((0 : Int) <= (total + (Z.quot (Znth i weights (0 : Int)) 100))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (PrefixUnitTotal weights (i + 1) (total + (Z.quot (Znth i weights (0 : Int)) 100)))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  ((total + (Z.quot (Znth i weights (0 : Int)) 100)) <= (2 * (i + 1)))

noncomputable def solver_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  ((0 : Int) <= (total + (Z.quot (Znth i weights (0 : Int)) 100)))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) ≠ (0 : Int))) ,
  (intArray.full w n weights)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ (Spec weights (0 : Int)) ” &&
  “ (SolverReturnBridge (0 : Int) (0 : Int)) ”
  &&  (intArray.full w n weights)
) ∨
(
forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SolverReturnBridge (0 : Int) (0 : Int)) ” &&
  “ (Spec weights (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) ≠ (0 : Int))) ,
  (SolverReturnBridge (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) ≠ (0 : Int))) ,
  (Spec weights (0 : Int))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) ≠ (0 : Int))) ,
  (PrefixUnitTotal weights n total)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) = (0 : Int))) ,
  (charArray.undef_full ( &( "reach" ) ) 205)
  ** (intArray.full w n weights)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= (sizeof(CHAR) * 205)) ” &&
  “ ((sizeof(CHAR) * 205) < INT_MAX) ”
  &&  (intArray.full w n weights)
  ** (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
) ∨
(
forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) = (0 : Int))) ,
  (charArray.undef_full ( &( "reach" ) ) 205)
|--
  “ (PrefixUnitTotal weights n total) ”
  &&  (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) = (0 : Int))) ,
  (charArray.undef_full ( &( "reach" ) ) 205)
|--
  “ (PrefixUnitTotal weights n total) ”

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) (PreH11 : ((Z.rem total 2) = (0 : Int))) ,
  (charArray.undef_full ( &( "reach" ) ) 205)
|--
  (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH11 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  (charArray.full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 205))))
  ** (intArray.full w n weights)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
) ∨
(
forall (weights : (List Int)) (n : Int) (total : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH11 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  (charArray.full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 205))))
|--
  (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
)

noncomputable def solver_entail_wit_5_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (total : Int) (retval : Int) ,
forall (PreH1 : (retval = (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))))) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH11 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  (charArray.full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205) ((@repeat_Z Int) ((0 : Int)) ((sizeof(CHAR) * 205))))
|--
  (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  (charArray.full ( &( "reach" ) ) 205 ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (205)))))
  ** (intArray.full w n weights)
|--
  EX reach_l : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ (ReachTable weights (0 : Int) total reach_l) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
) ∨
(
forall (weights : (List Int)) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  TT && emp 
|--
  “ (ReachTable weights (0 : Int) total ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (205))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  (ReachTable weights (0 : Int) total ((@replace_Znth Int) ((0 : Int)) (1) (((@repeat_Z Int) ((0 : Int)) (205)))))

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : (ReachTable weights (0 : Int) total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (ReachTable weights (0 : Int) total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Z.quot (Znth i weights (0 : Int)) 100) = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ ((Z.quot (Znth i weights (0 : Int)) 100) <= 2) ” &&
  “ (((Z.quot (Znth i weights (0 : Int)) 100) - 1) <= total) ” &&
  “ (total <= total) ” &&
  “ (ReachInnerProgress weights i total total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  TT && emp 
|--
  “ (ReachInnerProgress weights i total total reach_l) ” &&
  “ (((Z.quot (Znth i weights (0 : Int)) 100) - 1) <= total) ” &&
  “ ((Z.quot (Znth i weights (0 : Int)) 100) <= 2) ” &&
  “ (1 <= (Z.quot (Znth i weights (0 : Int)) 100)) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (ReachInnerProgress weights i total total reach_l)

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (((Z.quot (Znth i weights (0 : Int)) 100) - 1) <= total)

noncomputable def solver_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  ((Z.quot (Znth i weights (0 : Int)) 100) <= 2)

noncomputable def solver_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (1 <= (Z.quot (Znth i weights (0 : Int)) 100))

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s < u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (u = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= u) ” &&
  “ (u <= 2) ” &&
  “ (ReachTable weights (i + 1) total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s < u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) ,
  TT && emp 
|--
  “ (ReachTable weights (i + 1) total reach_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s < u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) ,
  (ReachTable weights (i + 1) total reach_l)

noncomputable def solver_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 ((@replace_Znth Int) (s) (1) (reach_l)))
  ** (intArray.full w n weights)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (u = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= u) ” &&
  “ (u <= 2) ” &&
  “ ((u - 1) <= (s - 1)) ” &&
  “ ((s - 1) <= total) ” &&
  “ (ReachInnerProgress weights i (s - 1) total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (ReachInnerProgress weights i (s - 1) total ((@replace_Znth Int) (s) (1) (reach_l))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (ReachInnerProgress weights i (s - 1) total ((@replace_Znth Int) (s) (1) (reach_l)))

noncomputable def solver_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) = (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 reach_l)
  ** (intArray.full w n weights)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (u = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= u) ” &&
  “ (u <= 2) ” &&
  “ ((u - 1) <= (s - 1)) ” &&
  “ ((s - 1) <= total) ” &&
  “ (ReachInnerProgress weights i (s - 1) total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (ReachInnerProgress weights i (s - 1) total reach_l) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) = (0 : Int))) ,
  (ReachInnerProgress weights i (s - 1) total reach_l)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i < n)) (PreH11 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH12 : (1 <= u)) (PreH13 : (u <= 2)) (PreH14 : (ReachTable weights (i + 1) total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (ReachTable weights (i + 1) total reach_l_2) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  EX reach_l_2 : (List Int),
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.quot total 2)) ” &&
  “ ((Z.quot total 2) < 205) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ (ReachTable weights n total reach_l_2) ” &&
  “ (Spec weights (Znth (Z.quot total 2) reach_l_2 (0 : Int))) ” &&
  “ (SolverReturnBridge (Znth (Z.quot total 2) reach_l_2 (0 : Int)) (Znth (Z.quot total 2) reach_l_2 (0 : Int))) ”
  &&  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l_2)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  TT && emp 
|--
  “ (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int))) ” &&
  “ (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int))) ” &&
  “ (ReachTable weights n total reach_l) ” &&
  “ ((Z.quot total 2) < 205) ” &&
  “ ((0 : Int) <= (Z.quot total 2)) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))

noncomputable def solver_entail_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))

noncomputable def solver_entail_wit_12_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (ReachTable weights n total reach_l)

noncomputable def solver_entail_wit_12_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  ((Z.quot total 2) < 205)

noncomputable def solver_entail_wit_12_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  ((0 : Int) <= (Z.quot total 2))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : ((0 : Int) <= (Z.quot total 2))) (PreH9 : ((Z.quot total 2) < 205)) (PreH10 : (PrefixUnitTotal weights n total)) (PreH11 : (ReachTable weights n total reach_l)) (PreH12 : (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))) (PreH13 : (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))) ,
  (intArray.full w n weights)
|--
  EX out : Int,
  “ (Spec weights out) ” &&
  “ (SolverReturnBridge out (Znth (Z.quot total 2) reach_l (0 : Int))) ”
  &&  (intArray.full w n weights)
) ∨
(
forall (weights : (List Int)) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : ((0 : Int) <= (Z.quot total 2))) (PreH9 : ((Z.quot total 2) < 205)) (PreH10 : (PrefixUnitTotal weights n total)) (PreH11 : (ReachTable weights n total reach_l)) (PreH12 : (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))) (PreH13 : (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec weights out) ” &&
  “ (SolverReturnBridge out (Znth (Z.quot total 2) reach_l (0 : Int))) ”
  &&  emp
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total)) (PreH8 : (Spec weights (0 : Int))) (PreH9 : (SolverReturnBridge (0 : Int) (0 : Int))) ,
  (intArray.full w n weights)
|--
  EX out : Int,
  “ (Spec weights out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (intArray.full w n weights)
) ∨
(
forall (weights : (List Int)) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : (PrefixUnitTotal weights n total)) (PreH8 : (Spec weights (0 : Int))) (PreH9 : (SolverReturnBridge (0 : Int) (0 : Int))) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec weights out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (i : Int) (total : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= total)) (PreH9 : (total <= (2 * i))) (PreH10 : (PrefixUnitTotal weights i total)) ,
  (intArray.full w n weights)
|--
  “ (i < n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= (2 * i)) ” &&
  “ (PrefixUnitTotal weights i total) ”
  &&  (((w + (i * sizeof(INT)))) # Int |-> ((Znth i weights (0 : Int))))
  ** (intArray.missing_i w i (0 : Int) n weights)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) (PreH9 : ((0 : Int) <= (sizeof(CHAR) * 205))) (PreH10 : ((sizeof(CHAR) * 205) < INT_MAX)) ,
  (intArray.full w n weights)
  ** (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
|--
  “ ((0 : Int) <= (sizeof(CHAR) * 205)) ” &&
  “ ((sizeof(CHAR) * 205) < INT_MAX) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 127) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= (sizeof(CHAR) * 205)) ” &&
  “ ((sizeof(CHAR) * 205) < INT_MAX) ”
  &&  (charArray.undef_full (( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR))) (sizeof(CHAR) * 205))
  ** (intArray.full w n weights)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : (PrefixUnitTotal weights n total)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ”
  &&  (((( &( "reach" ) ) + ((0 : Int) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i ( &( "reach" ) ) (0 : Int) (0 : Int) 205 ((@repeat_Z Int) ((0 : Int)) (205)))
  ** (intArray.full w n weights)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : (ReachTable weights i total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (i < n) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (ReachTable weights i total reach_l) ”
  &&  (((w + (i * sizeof(INT)))) # Int |-> ((Znth i weights (0 : Int))))
  ** (intArray.missing_i w i (0 : Int) n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ (s >= u) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (u = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= u) ” &&
  “ (u <= 2) ” &&
  “ ((u - 1) <= s) ” &&
  “ (s <= total) ” &&
  “ (ReachInnerProgress weights i s total reach_l) ”
  &&  (((( &( "reach" ) ) + ((s - u) * sizeof(CHAR)))) # Char |-> ((Znth (s - u) reach_l (0 : Int))))
  ** (charArray.missing_i ( &( "reach" ) ) (s - u) (0 : Int) 205 reach_l)
  ** (intArray.full w n weights)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) (i : Int) (u : Int) (s : Int) ,
forall (PreH1 : (s >= u)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH3 : (n = ((@Zlength Int) (weights)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : ((0 : Int) <= total)) (PreH7 : (total <= 200)) (PreH8 : ((Z.rem total 2) = (0 : Int))) (PreH9 : (PrefixUnitTotal weights n total)) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (u = (Z.quot (Znth i weights (0 : Int)) 100))) (PreH13 : (1 <= u)) (PreH14 : (u <= 2)) (PreH15 : ((u - 1) <= s)) (PreH16 : (s <= total)) (PreH17 : (ReachInnerProgress weights i s total reach_l)) (PreH18 : ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full ( &( "reach" ) ) 205 reach_l)
  ** (intArray.full w n weights)
|--
  “ (s >= u) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (u = (Z.quot (Znth i weights (0 : Int)) 100)) ” &&
  “ (1 <= u) ” &&
  “ (u <= 2) ” &&
  “ ((u - 1) <= s) ” &&
  “ (s <= total) ” &&
  “ (ReachInnerProgress weights i s total reach_l) ” &&
  “ ((Znth (s - u) reach_l (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "reach" ) ) + (s * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i ( &( "reach" ) ) s (0 : Int) 205 reach_l)
  ** (intArray.full w n weights)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights : (List Int)) (w : Int) (n : Int) (reach_l : (List Int)) (total : Int) ,
forall (PreH1 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200)))) (PreH2 : (n = ((@Zlength Int) (weights)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : ((0 : Int) <= total)) (PreH6 : (total <= 200)) (PreH7 : ((Z.rem total 2) = (0 : Int))) (PreH8 : ((0 : Int) <= (Z.quot total 2))) (PreH9 : ((Z.quot total 2) < 205)) (PreH10 : (PrefixUnitTotal weights n total)) (PreH11 : (ReachTable weights n total reach_l)) (PreH12 : (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int)))) (PreH13 : (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int)))) ,
  (intArray.full w n weights)
  ** (charArray.full ( &( "reach" ) ) 205 reach_l)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < n)) -> (((Znth j weights (0 : Int)) = 100) ∨ ((Znth j weights (0 : Int)) = 200))) ” &&
  “ (n = ((@Zlength Int) (weights))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100) ” &&
  “ ((0 : Int) <= total) ” &&
  “ (total <= 200) ” &&
  “ ((Z.rem total 2) = (0 : Int)) ” &&
  “ ((0 : Int) <= (Z.quot total 2)) ” &&
  “ ((Z.quot total 2) < 205) ” &&
  “ (PrefixUnitTotal weights n total) ” &&
  “ (ReachTable weights n total reach_l) ” &&
  “ (Spec weights (Znth (Z.quot total 2) reach_l (0 : Int))) ” &&
  “ (SolverReturnBridge (Znth (Z.quot total 2) reach_l (0 : Int)) (Znth (Z.quot total 2) reach_l (0 : Int))) ”
  &&  (((( &( "reach" ) ) + ((Z.quot total 2) * sizeof(CHAR)))) # Char |-> ((Znth (Z.quot total 2) reach_l (0 : Int))))
  ** (charArray.missing_i ( &( "reach" ) ) (Z.quot total 2) (0 : Int) 205 reach_l)
  ** (intArray.full w n weights)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P020_433A_kitahara_harukis_gift_goal
