import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P009_1696B_nit_destroys_the_universe_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((( &( "inside" ) )) # Int |->_)
  ** ((( &( "runs" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((( &( "runs" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "inside" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "runs" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= runs)) (PreH9 : (runs <= i)) (PreH10 : ((0 : Int) <= inside)) (PreH11 : (inside <= 1)) (PreH12 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((runs + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (runs + 1)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> ((runs + 1)))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> ((runs + 1)))
  ** ((( &( "inside" ) )) # Int |-> (1))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside ≠ (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> ((runs + 1)))
  ** ((( &( "inside" ) )) # Int |-> (1))
  ** (intArray.undef_seg a n 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ False ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> ((0 : Int)))
  ** (intArray.undef_seg a n 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> ((runs + 1)))
  ** ((( &( "inside" ) )) # Int |-> (1))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> ((runs + 1)))
  ** ((( &( "inside" ) )) # Int |-> (1))
  ** (intArray.undef_seg a n 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.undef_seg a n 200005)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= runs)) (PreH9 : (runs <= i)) (PreH10 : ((0 : Int) <= inside)) (PreH11 : (inside <= 1)) (PreH12 : (ScanState input i runs inside)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs > 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "runs" ) )) # Int |-> (runs))
  ** ((( &( "inside" ) )) # Int |-> (inside))
  ** (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (ScanState input (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (ScanState input (0 : Int) (0 : Int) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 100000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= 1000000000)))) ,
  (ScanState input (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= (i + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (ScanState input (i + 1) runs (0 : Int)) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  TT && emp 
|--
  “ (ScanState input (i + 1) runs (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (ScanState input (i + 1) runs (0 : Int))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (runs + 1)) ” &&
  “ ((runs + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ (ScanState input (i + 1) (runs + 1) 1) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  TT && emp 
|--
  “ (ScanState input (i + 1) (runs + 1) 1) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside = (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (ScanState input (i + 1) (runs + 1) 1)

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= (i + 1)) ” &&
  “ ((0 : Int) <= inside) ” &&
  “ (inside <= 1) ” &&
  “ (ScanState input (i + 1) runs inside) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  TT && emp 
|--
  “ (ScanState input (i + 1) runs inside) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH2 : (inside ≠ (0 : Int))) (PreH3 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH4 : (i < n)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 100000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= n)) (PreH11 : ((0 : Int) <= runs)) (PreH12 : (runs <= i)) (PreH13 : ((0 : Int) <= inside)) (PreH14 : (inside <= 1)) (PreH15 : (ScanState input i runs inside)) ,
  (ScanState input (i + 1) runs inside)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs > 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (Spec input 2) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs > 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  TT && emp 
|--
  “ (Spec input 2) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs > 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (Spec input 2)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs <= 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (Spec input runs) ”
  &&  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
) ∨
(
forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs <= 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  TT && emp 
|--
  “ (Spec input runs) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (runs <= 2)) (PreH2 : (i >= n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (Spec input runs)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= ((@Zlength Int) (input)))) (PreH4 : (((@Zlength Int) (input)) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : ((0 : Int) <= runs)) (PreH9 : (runs <= i)) (PreH10 : ((0 : Int) <= inside)) (PreH11 : (inside <= 1)) (PreH12 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= i) ” &&
  “ ((0 : Int) <= inside) ” &&
  “ (inside <= 1) ” &&
  “ (ScanState input i runs inside) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 200005)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside = (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (inside = (0 : Int)) ” &&
  “ ((Znth i input (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= i) ” &&
  “ ((0 : Int) <= inside) ” &&
  “ (inside <= 1) ” &&
  “ (ScanState input i runs inside) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 200005)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : ((Znth i input (0 : Int)) = (0 : Int))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= ((@Zlength Int) (input)))) (PreH5 : (((@Zlength Int) (input)) <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= runs)) (PreH10 : (runs <= i)) (PreH11 : ((0 : Int) <= inside)) (PreH12 : (inside <= 1)) (PreH13 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ ((Znth i input (0 : Int)) = (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= i) ” &&
  “ ((0 : Int) <= inside) ” &&
  “ (inside <= 1) ” &&
  “ (ScanState input i runs inside) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 200005)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (i : Int) (runs : Int) (inside : Int) ,
forall (PreH1 : (inside ≠ (0 : Int))) (PreH2 : ((Znth i input (0 : Int)) ≠ (0 : Int))) (PreH3 : (i < n)) (PreH4 : (n = ((@Zlength Int) (input)))) (PreH5 : (1 <= ((@Zlength Int) (input)))) (PreH6 : (((@Zlength Int) (input)) <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= runs)) (PreH11 : (runs <= i)) (PreH12 : ((0 : Int) <= inside)) (PreH13 : (inside <= 1)) (PreH14 : (ScanState input i runs inside)) ,
  (intArray.full a n input)
  ** (intArray.undef_seg a n 200005)
|--
  “ (inside ≠ (0 : Int)) ” &&
  “ ((Znth i input (0 : Int)) ≠ (0 : Int)) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input)))) -> (((0 : Int) <= (Znth k input (0 : Int))) ∧ ((Znth k input (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= runs) ” &&
  “ (runs <= i) ” &&
  “ ((0 : Int) <= inside) ” &&
  “ (inside <= 1) ” &&
  “ (ScanState input i runs inside) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i input (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n input)
  ** (intArray.undef_seg a n 200005)


structure VC_Correct [programVariables : CEnv] : Type where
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
  proof_of_solver_safety_wit_16 : solver_safety_wit_16 (programVariables := programVariables)
  proof_of_solver_safety_wit_17 : solver_safety_wit_17 (programVariables := programVariables)
  proof_of_solver_safety_wit_18 : solver_safety_wit_18 (programVariables := programVariables)
  proof_of_solver_safety_wit_19 : solver_safety_wit_19 (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P009_1696B_nit_destroys_the_universe_goal
