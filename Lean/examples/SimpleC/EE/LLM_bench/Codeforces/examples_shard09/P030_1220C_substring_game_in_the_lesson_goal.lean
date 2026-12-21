import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P030_1220C_substring_game_in_the_lesson_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "mn" ) )) # Char |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** (charArray.full s n text)
  ** (charArray.undef_full win n)
|--
  “ ((122 + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (122 + 1)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "mn" ) )) # Char |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** (charArray.full s n text)
  ** (charArray.undef_full win n)
|--
  “ (122 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 122) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "mn" ) )) # Char |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** (charArray.full s n text)
  ** (charArray.undef_full win n)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "mn" ) )) # Char |-> ((122 + 1)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** (charArray.full s n text)
  ** (charArray.undef_full win n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> (mn))
|--
  “ False ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> ((Znth k text (0 : Int))))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> ((Znth k text (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> (mn))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> (mn))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> (mn))
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "win" ) )) # Ptr |-> (win))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "mn" ) )) # Char |-> (mn))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (win : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (charArray.full s n text)
  ** (charArray.undef_full win n)
|--
  EX out : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (PrefixMinimum text (0 : Int) (122 + 1)) ” &&
  “ (SpecPrefix text (0 : Int) out) ”
  &&  (charArray.full s n text)
  ** (charArray.full win (0 : Int) out)
  ** (charArray.undef_seg win (0 : Int) n)
) ∨
(
forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  TT && emp 
|--
  “ (SpecPrefix text (0 : Int) (@List.nil Int)) ” &&
  “ (PrefixMinimum text (0 : Int) (122 + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (SpecPrefix text (0 : Int) (@List.nil Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 500000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH4 : (n = ((@Zlength Int) (text)))) ,
  (PrefixMinimum text (0 : Int) (122 + 1))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
|--
  EX out_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (PrefixMinimum text (k + 1) (Znth k text (0 : Int))) ” &&
  “ (SpecPrefix text (k + 1) out_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full win (k + 1) out_2)
  ** (charArray.undef_seg win (k + 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  TT && emp 
|--
  “ (SpecPrefix text (k + 1) (out ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (PrefixMinimum text (k + 1) (Znth k text (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (SpecPrefix text (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (PrefixMinimum text (k + 1) (Znth k text (0 : Int)))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
|--
  EX out_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (PrefixMinimum text (k + 1) mn) ” &&
  “ (SpecPrefix text (k + 1) out_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full win (k + 1) out_2)
  ** (charArray.undef_seg win (k + 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  TT && emp 
|--
  “ (SpecPrefix text (k + 1) (out ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (PrefixMinimum text (k + 1) mn) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (SpecPrefix text (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (PrefixMinimum text (k + 1) mn)

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
|--
  EX out_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= n) ” &&
  “ (PrefixMinimum text (k + 1) mn) ” &&
  “ (SpecPrefix text (k + 1) out_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full win (k + 1) out_2)
  ** (charArray.undef_seg win (k + 1) n)
) ∨
(
forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  TT && emp 
|--
  “ (SpecPrefix text (k + 1) (out ++ (1 :: (@List.nil Int)))) ” &&
  “ (PrefixMinimum text (k + 1) mn) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (SpecPrefix text (k + 1) (out ++ (1 :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (n : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) >= mn)) (PreH2 : (mn < (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (PrefixMinimum text (k + 1) mn)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn)) (PreH9 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win k out)
  ** (charArray.undef_seg win k n)
|--
  EX out_2 : (List Int),
  “ (Spec text out_2) ”
  &&  (charArray.full s n text)
  ** (charArray.full win n out_2)
) ∨
(
forall (text : (List Int)) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (k >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn)) (PreH9 : (SpecPrefix text k out)) ,
  (charArray.full win k out)
|--
  EX out_2 : (List Int),
  “ (Spec text out_2) ”
  &&  (charArray.full win n out_2)
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (k < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 500000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH5 : (n = ((@Zlength Int) (text)))) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= n)) (PreH8 : (PrefixMinimum text k mn)) (PreH9 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win k out)
  ** (charArray.undef_seg win k n)
|--
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char |-> ((Znth k text (0 : Int))))
  ** (charArray.missing_i s k (0 : Int) n text)
  ** (charArray.full win k out)
  ** (charArray.undef_seg win k n)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (mn >= (Znth k text (0 : Int)))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn)) (PreH10 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win k out)
  ** (charArray.undef_seg win k n)
|--
  “ (mn >= (Znth k text (0 : Int))) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((win + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg win (k + 1) n)
  ** (charArray.full s n text)
  ** (charArray.full win k out)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (mn < (Znth k text (0 : Int)))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn)) (PreH10 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win k out)
  ** (charArray.undef_seg win k n)
|--
  “ (mn < (Znth k text (0 : Int))) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((win + (k * sizeof(CHAR)))) # Char |->_)
  ** (charArray.undef_seg win (k + 1) n)
  ** (charArray.full s n text)
  ** (charArray.full win k out)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (mn >= (Znth k text (0 : Int)))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn)) (PreH10 : (SpecPrefix text k out)) ,
  (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** (charArray.full s n text)
|--
  “ (mn >= (Znth k text (0 : Int))) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char |-> ((Znth k text (0 : Int))))
  ** (charArray.missing_i s k (0 : Int) n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : (mn < (Znth k text (0 : Int)))) (PreH2 : (k < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 500000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH6 : (n = ((@Zlength Int) (text)))) (PreH7 : ((0 : Int) <= k)) (PreH8 : (k <= n)) (PreH9 : (PrefixMinimum text k mn)) (PreH10 : (SpecPrefix text k out)) ,
  (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
  ** (charArray.full s n text)
|--
  “ (mn < (Znth k text (0 : Int))) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char |-> ((Znth k text (0 : Int))))
  ** (charArray.missing_i s k (0 : Int) n text)
  ** (charArray.full win (k + 1) (out ++ (1 :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (text : (List Int)) (s : Int) (n : Int) (win : Int) (out : (List Int)) (k : Int) (mn : Int) ,
forall (PreH1 : ((Znth k text (0 : Int)) < mn)) (PreH2 : (mn >= (Znth k text (0 : Int)))) (PreH3 : (k < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 500000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122)))) (PreH7 : (n = ((@Zlength Int) (text)))) (PreH8 : ((0 : Int) <= k)) (PreH9 : (k <= n)) (PreH10 : (PrefixMinimum text k mn)) (PreH11 : (SpecPrefix text k out)) ,
  (charArray.full s n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)
|--
  “ ((Znth k text (0 : Int)) < mn) ” &&
  “ (mn >= (Znth k text (0 : Int))) ” &&
  “ (k < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 500000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((97 <= (Znth i text (0 : Int))) ∧ ((Znth i text (0 : Int)) <= 122))) ” &&
  “ (n = ((@Zlength Int) (text))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= n) ” &&
  “ (PrefixMinimum text k mn) ” &&
  “ (SpecPrefix text k out) ”
  &&  (((s + (k * sizeof(CHAR)))) # Char |-> ((Znth k text (0 : Int))))
  ** (charArray.missing_i s k (0 : Int) n text)
  ** (charArray.full win (k + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg win (k + 1) n)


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P030_1220C_substring_game_in_the_lesson_goal
