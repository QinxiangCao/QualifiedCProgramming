import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P018_1382B_sequential_nim_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  ((( &( "c" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full a n piles)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ ((c + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (c + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((c ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c ≠ n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : ((0 : Int) <= c)) (PreH6 : (c <= n)) (PreH7 : (LeadingOnes piles c)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** (intArray.full a n piles)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  TT && emp 
|--
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (piles)))) ,
  forall (i : Int), ((((0 : Int) <= i) ∧ (i < (0 : Int))) -> ((Znth i piles (0 : Int)) = 1))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) = 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (c + 1)) ” &&
  “ ((c + 1) <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < (c + 1))) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (intArray.full a n piles)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ (LeadingOnes piles c) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  TT && emp 
|--
  “ (LeadingOnes piles c) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : (c >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (LeadingOnes piles c)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ (LeadingOnes piles c) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  TT && emp 
|--
  “ (LeadingOnes piles c) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Znth c piles (0 : Int)) ≠ 1)) (PreH2 : (c < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= c)) (PreH8 : (c <= n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (LeadingOnes piles c)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) ≠ (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) ≠ (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) = (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem c 2) = (0 : Int))) (PreH2 : (c ≠ n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) ≠ 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) ≠ 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  (intArray.full a n piles)
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  (intArray.full a n piles)
) ∨
(
forall (piles : (List Int)) (n : Int) (c : Int) ,
forall (PreH1 : ((Z.rem n 2) = 1)) (PreH2 : (c = n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Int) (piles)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : (LeadingOnes piles c)) ,
  TT && emp 
|--
  EX out : Int,
  “ (Spec piles out) ” &&
  “ (SolverReturnBridge out 1) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (piles : (List Int)) (a : Int) (n : Int) (c : Int) ,
forall (PreH1 : (c < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (piles)))) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= c)) (PreH7 : (c <= n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1))) ,
  (intArray.full a n piles)
|--
  “ (c < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (piles))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i piles (0 : Int))) ∧ ((Znth i piles (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c <= n) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < c)) -> ((Znth i piles (0 : Int)) = 1)) ”
  &&  (((a + (c * sizeof(INT)))) # Int |-> ((Znth c piles (0 : Int))))
  ** (intArray.missing_i a c (0 : Int) n piles)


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
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_return_wit_4 : solver_return_wit_4 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P018_1382B_sequential_nim_goal
