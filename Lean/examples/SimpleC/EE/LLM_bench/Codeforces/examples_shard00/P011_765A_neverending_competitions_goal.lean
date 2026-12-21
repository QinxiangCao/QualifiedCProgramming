import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_lib

import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P011_765A_neverending_competitions_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (home : Int) (flights : Int) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : (((@Zlength Int) (home_data)) = 3)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH3 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH4 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH5 : (Pre home_data flights_data)) (PreH6 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH7 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "home" ) )) # Ptr |-> (home))
  ** ((( &( "flights" ) )) # Ptr |-> (flights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (home : Int) (flights : Int) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : (((@Zlength Int) (home_data)) = 3)) (PreH2 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH3 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH4 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH5 : (Pre home_data flights_data)) (PreH6 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH7 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH8 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  ((( &( "home" ) )) # Ptr |-> (home))
  ** ((( &( "flights" ) )) # Ptr |-> (flights))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (home : Int) (flights : Int) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
|--
  EX result : (List Int),
  “ (Spec home_data flights_data result) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (result = (99 :: (111 :: (110 :: (116 :: (101 :: (115 :: (116 :: (@List.nil Int))))))))) ”
  &&  (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
) ∨
(
forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  TT && emp 
|--
  “ (Spec home_data flights_data (99 :: (111 :: (110 :: (116 :: (101 :: (115 :: (116 :: (@List.nil Int))))))))) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) ≠ (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (Spec home_data flights_data (99 :: (111 :: (110 :: (116 :: (101 :: (115 :: (116 :: (@List.nil Int)))))))))

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (home : Int) (flights : Int) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
|--
  EX result : (List Int),
  “ (Spec home_data flights_data result) ” &&
  “ (1 = 1) ” &&
  “ (result = (104 :: (111 :: (109 :: (101 :: (@List.nil Int)))))) ”
  &&  (store_string home home_data)
  ** (charArray2.mixed_full flights n 16 flight_rows)
) ∨
(
forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  TT && emp 
|--
  “ (Spec home_data flights_data (104 :: (111 :: (109 :: (101 :: (@List.nil Int)))))) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (home_data : (List Int)) (flights_data : (List ((List Int) × (List Int)))) (flight_rows : (List (List (Option Int)))) (n : Int) ,
forall (__default : ((List Int) × (List Int))),
forall (PreH1 : ((Z.land n 1) = (0 : Int))) (PreH2 : (((@Zlength Int) (home_data)) = 3)) (PreH3 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((65 <= (Znth j home_data (0 : Int))) ∧ ((Znth j home_data (0 : Int)) <= 90)))) (PreH4 : (1 <= ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH5 : (((@Zlength ((List Int) × (List Int))) (flights_data)) <= 100)) (PreH6 : (Pre home_data flights_data)) (PreH7 : (n = ((@Zlength ((List Int) × (List Int))) (flights_data)))) (PreH8 : (((@Zlength (List (Option Int))) (flight_rows)) = n)) (PreH9 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((((((((@Zlength Int) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default))))) = 3) ∧ (((@Zlength Int) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default))))) = 3)) ∧ (((@Zlength (Option Int)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int)))))) = 16)) ∧ forall (j : Int), ((((0 : Int) <= j) ∧ (j < 3)) -> ((((((65 <= ((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int)))) ∧ (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (65 <= ((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))) ∧ (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))) <= 90)) ∧ (((@Znth (Option Int)) (j) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.fst (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))) ∧ (((@Znth (Option Int)) ((5 + j)) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (((@Znth Int) (j) (((@Prod.snd (List Int) (List Int)) ((Znth i flights_data __default)))) ((0 : Int))))))))) ∧ (((@Znth (Option Int)) (3) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (45)))) ∧ (((@Znth (Option Int)) (4) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) (62)))) ∧ (((@Znth (Option Int)) (8) (((@Znth (List (Option Int))) (i) (flight_rows) ((@List.nil (Option Int))))) ((@Option.none Int))) = ((@Option.some Int) ((0 : Int))))))) ,
  (Spec home_data flights_data (104 :: (111 :: (109 :: (101 :: (@List.nil Int))))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P011_765A_neverending_competitions_goal
