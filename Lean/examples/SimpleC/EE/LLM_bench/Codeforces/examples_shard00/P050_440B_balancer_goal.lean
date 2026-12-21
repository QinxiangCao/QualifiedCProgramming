import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P050_440B_balancer_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "sum" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "sum" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum_2 + (Znth i values (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> ((sum_2 + (Znth i values (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
|--
  “ ((sum_2 + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (sum_2 + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** ((( &( "balance" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "target" ) )) # Int64 |-> ((Z.quot sum_2 n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((( &( "balance" ) )) # Int64 |->_)
  ** ((( &( "target" ) )) # Int64 |-> ((Z.quot sum_2 n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((( &( "target" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** (int64Array.full a n values)
|--
  “ ((sum_2 ≠ (-9223372036854775808)) ∨ (n ≠ (-1))) ” &&
  “ (n ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "balance" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "target" ) )) # Int64 |-> ((Z.quot sum_2 n)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** (int64Array.full a n values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (Pre values)) (PreH6 : (sum_2 = (ListLib.sum (values)))) (PreH7 : ((0 : Int) <= sum_2)) (PreH8 : (sum_2 <= (1000000000 * n))) (PreH9 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH10 : ((0 : Int) <= target)) (PreH11 : (target <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (balance = (PrefixImbalance (values) (i)))) (PreH15 : (((-1000000000) * i) <= balance)) (PreH16 : (balance <= (1000000000 * i))) (PreH17 : (answer = (PrefixTransportCost (values) (i)))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((1000000000 * i) * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> (balance))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (int64Array.full a n values)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : (((@Zlength Int) (values)) = n)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH5 : (Pre values)) (PreH6 : (sum_2 = (ListLib.sum (values)))) (PreH7 : ((0 : Int) <= sum_2)) (PreH8 : (sum_2 <= (1000000000 * n))) (PreH9 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH10 : ((0 : Int) <= target)) (PreH11 : (target <= 1000000000)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= (n - 1))) (PreH14 : (balance = (PrefixImbalance (values) (i)))) (PreH15 : (((-1000000000) * i) <= balance)) (PreH16 : (balance <= (1000000000 * i))) (PreH17 : (answer = (PrefixTransportCost (values) (i)))) (PreH18 : ((0 : Int) <= answer)) (PreH19 : (answer <= ((1000000000 * i) * i))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> (balance))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (int64Array.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> (balance))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((balance + ((Znth i values (0 : Int)) - target)) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (balance + ((Znth i values (0 : Int)) - target))) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> (balance))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ (((Znth i values (0 : Int)) - target) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i values (0 : Int)) - target)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (balance + ((Znth i values (0 : Int)) - target)))) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (-(balance + ((Znth i values (0 : Int)) - target))))) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((balance + ((Znth i values (0 : Int)) - target)) ≠ (-9223372036854775808)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (-(balance + ((Znth i values (0 : Int)) - target))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (-(balance + ((Znth i values (0 : Int)) - target))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (balance + ((Znth i values (0 : Int)) - target)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "sum" ) )) # Int64 |-> (sum_2))
  ** ((( &( "target" ) )) # Int64 |-> (target))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "balance" ) )) # Int64 |-> ((balance + ((Znth i values (0 : Int)) - target))))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (balance + ((Znth i values (0 : Int)) - target)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (values))))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1000000000 * (0 : Int))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  TT && emp 
|--
  “ ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (values))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (values)))) (PreH2 : (((@Zlength Int) (values)) <= 50000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (values)))) -> (((0 : Int) <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 1000000000)))) (PreH4 : (Pre values)) (PreH5 : (n = ((@Zlength Int) (values)))) ,
  ((0 : Int) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (values)))))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((sum_2 + (Znth i values (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (values))))) ” &&
  “ ((0 : Int) <= (sum_2 + (Znth i values (0 : Int)))) ” &&
  “ ((sum_2 + (Znth i values (0 : Int))) <= (1000000000 * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ ((sum_2 + (Znth i values (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (values))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((sum_2 + (Znth i values (0 : Int))) = (ListLib.sum (((@sublist Int) ((0 : Int)) ((i + 1)) (values)))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ ((Z.quot sum_2 n) = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= (Z.quot sum_2 n)) ” &&
  “ ((Z.quot sum_2 n) <= 1000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((0 : Int) = (PrefixImbalance (values) ((0 : Int)))) ” &&
  “ (((-1000000000) * (0 : Int)) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (1000000000 * (0 : Int))) ” &&
  “ ((0 : Int) = (PrefixTransportCost (values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((1000000000 * (0 : Int)) * (0 : Int))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  TT && emp 
|--
  “ ((0 : Int) = (PrefixTransportCost (values) ((0 : Int)))) ” &&
  “ ((0 : Int) = (PrefixImbalance (values) ((0 : Int)))) ” &&
  “ ((Z.quot sum_2 n) <= 1000000000) ” &&
  “ ((0 : Int) <= (Z.quot sum_2 n)) ” &&
  “ ((Z.quot sum_2 n) = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ (sum_2 = (ListLib.sum (values))) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((0 : Int) = (PrefixTransportCost (values) ((0 : Int))))

noncomputable def solver_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((0 : Int) = (PrefixImbalance (values) ((0 : Int))))

noncomputable def solver_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((Z.quot sum_2 n) <= 1000000000)

noncomputable def solver_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((0 : Int) <= (Z.quot sum_2 n))

noncomputable def solver_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  ((Z.quot sum_2 n) = (Z.quot (ListLib.sum (values)) n))

noncomputable def solver_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (sum_2 = (ListLib.sum (values)))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ (target = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) <= (1000000000 * (i + 1))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((0 : Int) <= (answer + (-(balance + ((Znth i values (0 : Int)) - target))))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= ((1000000000 * (i + 1)) * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= ((1000000000 * (i + 1)) * (i + 1))) ” &&
  “ ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) <= ((1000000000 * (i + 1)) * (i + 1)))

noncomputable def solver_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((answer + (-(balance + ((Znth i values (0 : Int)) - target)))) = (PrefixTransportCost (values) ((i + 1))))

noncomputable def solver_entail_wit_4_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target)))

noncomputable def solver_entail_wit_4_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) < (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1))))

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ (target = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target <= 1000000000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (n - 1)) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ” &&
  “ (((-1000000000) * (i + 1)) <= (balance + ((Znth i values (0 : Int)) - target))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) <= (1000000000 * (i + 1))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((0 : Int) <= (answer + (balance + ((Znth i values (0 : Int)) - target)))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= ((1000000000 * (i + 1)) * (i + 1))) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= ((1000000000 * (i + 1)) * (i + 1))) ” &&
  “ ((answer + (balance + ((Znth i values (0 : Int)) - target))) = (PrefixTransportCost (values) ((i + 1)))) ” &&
  “ ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((answer + (balance + ((Znth i values (0 : Int)) - target))) <= ((1000000000 * (i + 1)) * (i + 1)))

noncomputable def solver_entail_wit_4_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((answer + (balance + ((Znth i values (0 : Int)) - target))) = (PrefixTransportCost (values) ((i + 1))))

noncomputable def solver_entail_wit_4_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((balance + ((Znth i values (0 : Int)) - target)) >= (0 : Int))) (PreH2 : ((i + 1) < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : (((@Zlength Int) (values)) = n)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH7 : (Pre values)) (PreH8 : (sum_2 = (ListLib.sum (values)))) (PreH9 : ((0 : Int) <= sum_2)) (PreH10 : (sum_2 <= (1000000000 * n))) (PreH11 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH12 : ((0 : Int) <= target)) (PreH13 : (target <= 1000000000)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= (n - 1))) (PreH16 : (balance = (PrefixImbalance (values) (i)))) (PreH17 : (((-1000000000) * i) <= balance)) (PreH18 : (balance <= (1000000000 * i))) (PreH19 : (answer = (PrefixTransportCost (values) (i)))) (PreH20 : ((0 : Int) <= answer)) (PreH21 : (answer <= ((1000000000 * i) * i))) ,
  ((balance + ((Znth i values (0 : Int)) - target)) = (PrefixImbalance (values) ((i + 1))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.Spec  values answer) ”
  &&  (int64Array.full a n values)
) ∨
(
forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.Spec  values answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib.Spec  values answer)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (i : Int) (sum_2 : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values)))))) (PreH10 : ((0 : Int) <= sum_2)) (PreH11 : (sum_2 <= (1000000000 * i))) ,
  (int64Array.full a n values)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (sum_2 = (ListLib.sum (((@sublist Int) ((0 : Int)) (i) (values))))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * i)) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (a : Int) (n : Int) (sum_2 : Int) (target : Int) (i : Int) (balance : Int) (answer : Int) ,
forall (PreH1 : ((i + 1) < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : (((@Zlength Int) (values)) = n)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000)))) (PreH6 : (Pre values)) (PreH7 : (sum_2 = (ListLib.sum (values)))) (PreH8 : ((0 : Int) <= sum_2)) (PreH9 : (sum_2 <= (1000000000 * n))) (PreH10 : (target = (Z.quot (ListLib.sum (values)) n))) (PreH11 : ((0 : Int) <= target)) (PreH12 : (target <= 1000000000)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= (n - 1))) (PreH15 : (balance = (PrefixImbalance (values) (i)))) (PreH16 : (((-1000000000) * i) <= balance)) (PreH17 : (balance <= (1000000000 * i))) (PreH18 : (answer = (PrefixTransportCost (values) (i)))) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= ((1000000000 * i) * i))) ,
  (int64Array.full a n values)
|--
  “ ((i + 1) < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength Int) (values)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 1000000000))) ” &&
  “ (Pre values) ” &&
  “ (sum_2 = (ListLib.sum (values))) ” &&
  “ ((0 : Int) <= sum_2) ” &&
  “ (sum_2 <= (1000000000 * n)) ” &&
  “ (target = (Z.quot (ListLib.sum (values)) n)) ” &&
  “ ((0 : Int) <= target) ” &&
  “ (target <= 1000000000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (n - 1)) ” &&
  “ (balance = (PrefixImbalance (values) (i))) ” &&
  “ (((-1000000000) * i) <= balance) ” &&
  “ (balance <= (1000000000 * i)) ” &&
  “ (answer = (PrefixTransportCost (values) (i))) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= ((1000000000 * i) * i)) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64 |-> ((Znth i values (0 : Int))))
  ** (int64Array.missing_i a i (0 : Int) n values)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_goal
