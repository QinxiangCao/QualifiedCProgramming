import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P014_1784A_monsters_easy_version_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  ((( &( "spent" ) )) # Int64 |->_)
  ** (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  ((( &( "kept" ) )) # Int |->_)
  ** ((( &( "spent" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "kept" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "spent" ) )) # Int64 |-> ((0 : Int)))
  ** (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
  ** (intArray.full a n sorted)
|--
  “ ((kept + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (kept + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  ((( &( "next" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
  ** (intArray.full a n sorted)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "next" ) )) # Int |-> ((Znth i sorted (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
|--
  “ ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "next" ) )) # Int |-> ((Znth i sorted (0 : Int))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
|--
  “ (((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "next" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
|--
  “ ((spent + ((Znth i sorted (0 : Int)) - (kept + 1))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (spent + ((Znth i sorted (0 : Int)) - (kept + 1)))) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "next" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> (kept))
  ** ((( &( "spent" ) )) # Int64 |-> (spent))
|--
  “ (((Znth i sorted (0 : Int)) - (kept + 1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i sorted (0 : Int)) - (kept + 1))) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((Znth i sorted (0 : Int))))
  ** ((( &( "spent" ) )) # Int64 |-> ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((Znth i sorted (0 : Int))))
  ** ((( &( "spent" ) )) # Int64 |-> ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "spent" ) )) # Int64 |-> ((spent + ((Znth i sorted (0 : Int)) - (kept + 1)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "kept" ) )) # Int |-> ((kept + 1)))
  ** ((( &( "spent" ) )) # Int64 |-> ((spent + ((Znth i sorted (0 : Int)) - (kept + 1)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (Permutation input sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (FullPreparationSpecBridge input sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((0 : Int) * n)) ” &&
  “ (PrefixGreedyState input sorted_2 (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  TT && emp 
|--
  “ (PrefixGreedyState input sorted (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  (PrefixGreedyState input sorted (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) ,
forall (PreH1 : (Permutation input sorted)) (PreH2 : (increasing sorted)) (PreH3 : (((@Zlength Int) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted)) (PreH5 : (n = ((@Zlength Int) (input)))) (PreH6 : (1 <= ((@Zlength Int) (input)))) (PreH7 : (((@Zlength Int) (input)) <= 200000)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (Permutation input sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (FullPreparationSpecBridge input sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (Znth i sorted (0 : Int))) ” &&
  “ ((Znth i sorted (0 : Int)) <= (i + 1)) ” &&
  “ ((0 : Int) <= (spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))) ” &&
  “ ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))) <= ((i + 1) * n)) ” &&
  “ (PrefixGreedyState input sorted_2 (i + 1) (Znth i sorted (0 : Int)) (spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  TT && emp 
|--
  “ (PrefixGreedyState input sorted (i + 1) (Znth i sorted (0 : Int)) (spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int))))) ” &&
  “ ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))) <= ((i + 1) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (PrefixGreedyState input sorted (i + 1) (Znth i sorted (0 : Int)) (spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  ((spent + ((Znth i sorted (0 : Int)) - (Znth i sorted (0 : Int)))) <= ((i + 1) * n))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  EX sorted_2 : (List Int),
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted_2)) = n) ” &&
  “ (Permutation input sorted_2) ” &&
  “ (increasing sorted_2) ” &&
  “ (FullPreparationSpecBridge input sorted_2) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted_2 (0 : Int))) ∧ ((Znth k sorted_2 (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (kept + 1)) ” &&
  “ ((kept + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= (spent + ((Znth i sorted (0 : Int)) - (kept + 1)))) ” &&
  “ ((spent + ((Znth i sorted (0 : Int)) - (kept + 1))) <= ((i + 1) * n)) ” &&
  “ (PrefixGreedyState input sorted_2 (i + 1) (kept + 1) (spent + ((Znth i sorted (0 : Int)) - (kept + 1)))) ”
  &&  (intArray.full a n sorted_2)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  TT && emp 
|--
  “ (PrefixGreedyState input sorted (i + 1) (kept + 1) (spent + ((Znth i sorted (0 : Int)) - (kept + 1)))) ” &&
  “ ((spent + ((Znth i sorted (0 : Int)) - (kept + 1))) <= ((i + 1) * n)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (PrefixGreedyState input sorted (i + 1) (kept + 1) (spent + ((Znth i sorted (0 : Int)) - (kept + 1))))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  ((spent + ((Znth i sorted (0 : Int)) - (kept + 1))) <= ((i + 1) * n))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  EX post : (List Int),
  “ (Spec input spent) ”
  &&  (intArray.full a n post)
) ∨
(
forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  TT && emp 
|--
  “ (Spec input spent) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  (Spec input spent)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input)))) (PreH2 : (1 <= ((@Zlength Int) (input)))) (PreH3 : (((@Zlength Int) (input)) <= 200000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input)))))) ,
  (intArray.full a n input)
|--
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= ((@Zlength Int) (input))) ” &&
  “ (((@Zlength Int) (input)) <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input)))) -> ((1 <= (Znth i input (0 : Int))) ∧ ((Znth i input (0 : Int)) <= ((@Zlength Int) (input))))) ”
  &&  (intArray.full a n input)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Int) (sorted)) = n)) (PreH6 : (Permutation input sorted)) (PreH7 : (increasing sorted)) (PreH8 : (FullPreparationSpecBridge input sorted)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i <= n)) (PreH12 : ((0 : Int) <= kept)) (PreH13 : (kept <= i)) (PreH14 : ((0 : Int) <= spent)) (PreH15 : (spent <= (i * n))) (PreH16 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ (FullPreparationSpecBridge input sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= kept) ” &&
  “ (kept <= i) ” &&
  “ ((0 : Int) <= spent) ” &&
  “ (spent <= (i * n)) ” &&
  “ (PrefixGreedyState input sorted i kept spent) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  “ ((kept + 1) > (Znth i sorted (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ (FullPreparationSpecBridge input sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= kept) ” &&
  “ (kept <= i) ” &&
  “ ((0 : Int) <= spent) ” &&
  “ (spent <= (i * n)) ” &&
  “ (PrefixGreedyState input sorted i kept spent) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) > (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  “ ((kept + 1) > (Znth i sorted (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ (FullPreparationSpecBridge input sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= kept) ” &&
  “ (kept <= i) ” &&
  “ ((0 : Int) <= spent) ” &&
  “ (spent <= (i * n)) ” &&
  “ (PrefixGreedyState input sorted i kept spent) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input : (List Int)) (a : Int) (n : Int) (sorted : (List Int)) (i : Int) (kept : Int) (spent : Int) ,
forall (PreH1 : ((kept + 1) <= (Znth i sorted (0 : Int)))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Int) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Int) (sorted)) = n)) (PreH7 : (Permutation input sorted)) (PreH8 : (increasing sorted)) (PreH9 : (FullPreparationSpecBridge input sorted)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : ((0 : Int) <= kept)) (PreH14 : (kept <= i)) (PreH15 : ((0 : Int) <= spent)) (PreH16 : (spent <= (i * n))) (PreH17 : (PrefixGreedyState input sorted i kept spent)) ,
  (intArray.full a n sorted)
|--
  “ ((kept + 1) <= (Znth i sorted (0 : Int))) ” &&
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 200000) ” &&
  “ (((@Zlength Int) (sorted)) = n) ” &&
  “ (Permutation input sorted) ” &&
  “ (increasing sorted) ” &&
  “ (FullPreparationSpecBridge input sorted) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k sorted (0 : Int))) ∧ ((Znth k sorted (0 : Int)) <= n))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= kept) ” &&
  “ (kept <= i) ” &&
  “ ((0 : Int) <= spent) ” &&
  “ (spent <= (i * n)) ” &&
  “ (PrefixGreedyState input sorted i kept spent) ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i sorted (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n sorted)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_goal
