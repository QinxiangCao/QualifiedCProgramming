import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P027_1800D_remove_two_letters_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "answer" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "answer" ) )) # Int |-> ((n - 1)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : ((i + 2) <= n)) (PreH7 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH8 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH9 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH10 : (1 <= answer)) (PreH11 : (answer <= (n - 1))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : ((i + 2) <= n)) (PreH7 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH8 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH9 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH10 : (1 <= answer)) (PreH11 : (answer <= (n - 1))) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
  ** (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) < n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((i + 2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 2)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) < n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((answer - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (answer - 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer - 1)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> ((answer - 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int |-> (answer))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (3 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + 2) <= n) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((0 : Int)))) ” &&
  “ ((EqualGapTwoCount (text) ((0 : Int))) <= (0 : Int)) ” &&
  “ ((n - 1) = ((n - 1) - (EqualGapTwoCount (text) ((0 : Int))))) ” &&
  “ (1 <= (n - 1)) ” &&
  “ ((n - 1) <= (n - 1)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  TT && emp 
|--
  “ ((n - 1) = ((n - 1) - (EqualGapTwoCount (text) ((0 : Int))))) ” &&
  “ ((EqualGapTwoCount (text) ((0 : Int))) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((n - 1) = ((n - 1) - (EqualGapTwoCount (text) ((0 : Int)))))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((EqualGapTwoCount (text) ((0 : Int))) <= (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (3 <= ((@Zlength Int) (text)))) (PreH2 : (((@Zlength Int) (text)) <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (text)))) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((0 : Int) <= (EqualGapTwoCount (text) ((0 : Int))))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (3 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (((i + 1) + 2) <= n) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1)))) ” &&
  “ ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1)) ” &&
  “ ((answer - 1) = ((n - 1) - (EqualGapTwoCount (text) ((i + 1))))) ” &&
  “ (1 <= (answer - 1)) ” &&
  “ ((answer - 1) <= (n - 1)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  TT && emp 
|--
  “ (1 <= (answer - 1)) ” &&
  “ ((answer - 1) = ((n - 1) - (EqualGapTwoCount (text) ((i + 1))))) ” &&
  “ ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1)) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (1 <= (answer - 1))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  ((answer - 1) = ((n - 1) - (EqualGapTwoCount (text) ((i + 1)))))

noncomputable def solver_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1))

noncomputable def solver_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1))))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (3 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ (((i + 1) + 2) <= n) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1)))) ” &&
  “ ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1)) ” &&
  “ (answer = ((n - 1) - (EqualGapTwoCount (text) ((i + 1))))) ” &&
  “ (1 <= answer) ” &&
  “ (answer <= (n - 1)) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  TT && emp 
|--
  “ (answer = ((n - 1) - (EqualGapTwoCount (text) ((i + 1))))) ” &&
  “ ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1)) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  (answer = ((n - 1) - (EqualGapTwoCount (text) ((i + 1)))))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  ((EqualGapTwoCount (text) ((i + 1))) <= (i + 1))

noncomputable def solver_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((i + 2) < n)) (PreH3 : (3 <= ((@Zlength Int) (text)))) (PreH4 : (((@Zlength Int) (text)) <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : ((i + 2) <= n)) (PreH9 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH10 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH11 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH12 : (1 <= answer)) (PreH13 : (answer <= (n - 1))) ,
  ((0 : Int) <= (EqualGapTwoCount (text) ((i + 1))))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) >= n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib.Spec  text answer) ”
  &&  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) >= n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib.Spec  text answer) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) >= n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_lib.Spec  text answer)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) < n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((i + 2) < n) ” &&
  “ (3 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) (i))) ” &&
  “ ((EqualGapTwoCount (text) (i)) <= i) ” &&
  “ (answer = ((n - 1) - (EqualGapTwoCount (text) (i)))) ” &&
  “ (1 <= answer) ” &&
  “ (answer <= (n - 1)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (i : Int) (answer : Int) ,
forall (PreH1 : ((i + 2) < n)) (PreH2 : (3 <= ((@Zlength Int) (text)))) (PreH3 : (((@Zlength Int) (text)) <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : ((i + 2) <= n)) (PreH8 : ((0 : Int) <= (EqualGapTwoCount (text) (i)))) (PreH9 : ((EqualGapTwoCount (text) (i)) <= i)) (PreH10 : (answer = ((n - 1) - (EqualGapTwoCount (text) (i))))) (PreH11 : (1 <= answer)) (PreH12 : (answer <= (n - 1))) ,
  (charArray.full s (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((i + 2) < n) ” &&
  “ (3 <= ((@Zlength Int) (text))) ” &&
  “ (((@Zlength Int) (text)) <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (text)))) -> ((97 <= (Znth k text (0 : Int))) ∧ ((Znth k text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ ((i + 2) <= n) ” &&
  “ ((0 : Int) <= (EqualGapTwoCount (text) (i))) ” &&
  “ ((EqualGapTwoCount (text) (i)) <= i) ” &&
  “ (answer = ((n - 1) - (EqualGapTwoCount (text) (i)))) ” &&
  “ (1 <= answer) ” &&
  “ (answer <= (n - 1)) ”
  &&  (((s + ((i + 2) * sizeof(CHAR)))) # Char |-> ((Znth (i + 2) (text ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s (i + 2) (0 : Int) (n + 1) (text ++ ((0 : Int) :: (@List.nil Int))))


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
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P027_1800D_remove_two_letters_goal
