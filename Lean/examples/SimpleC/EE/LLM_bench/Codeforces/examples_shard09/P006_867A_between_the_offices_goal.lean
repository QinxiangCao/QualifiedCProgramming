import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P006_867A_between_the_offices_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH2 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (n = ((@Zlength Int) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH2 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (n = ((@Zlength Int) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (83 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 83) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "s" ) )) # Ptr |-> (s))
|--
  “ (70 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 70) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (days))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70))) ”
  &&  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (days : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  TT && emp 
|--
  “ (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (n : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (days)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer (0 : Int)) ”
  &&  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (days : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  TT && emp 
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 70)) (PreH2 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH3 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH5 : (n = ((@Zlength Int) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer 1) ”
  &&  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (days : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 70)) (PreH2 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH3 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH5 : (n = ((@Zlength Int) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  TT && emp 
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer 1) ”
  &&  emp
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 70)) (PreH2 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH3 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH5 : (n = ((@Zlength Int) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer (0 : Int)) ”
  &&  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (days : (List Int)) (n : Int) ,
forall (PreH1 : ((Znth (n - 1) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ 70)) (PreH2 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH3 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH5 : (n = ((@Zlength Int) (days)))) (PreH6 : (2 <= n)) (PreH7 : (n <= 100)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  TT && emp 
|--
  EX answer : Bool,
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_lib.Spec  days answer) ” &&
  “ (VerdictCode answer (0 : Int)) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH2 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (n = ((@Zlength Int) (days)))) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (days))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70))) ”
  &&  (((s + ((0 : Int) * sizeof(CHAR)))) # Char |-> ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (0 : Int) (0 : Int) (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (days : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83)) (PreH2 : (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH3 : (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int))))) (PreH4 : (n = ((@Zlength Int) (days)))) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70)))) ,
  (charArray.full s (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((Znth (0 : Int) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = 83) ” &&
  “ (((@Znth Int) ((0 : Int)) (days) ((0 : Int))) = ((@Znth Int) ((0 : Int)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (((@Znth Int) ((n - 1)) (days) ((0 : Int))) = ((@Znth Int) ((n - 1)) ((days ++ ((0 : Int) :: (@List.nil Int)))) ((0 : Int)))) ” &&
  “ (n = ((@Zlength Int) (days))) ” &&
  “ (2 <= n) ” &&
  “ (n <= 100) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i days (0 : Int)) = 83) ∨ ((Znth i days (0 : Int)) = 70))) ”
  &&  (((s + ((n - 1) * sizeof(CHAR)))) # Char |-> ((Znth (n - 1) (days ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (n - 1) (0 : Int) (n + 1) (days ++ ((0 : Int) :: (@List.nil Int))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P006_867A_between_the_offices_goal
