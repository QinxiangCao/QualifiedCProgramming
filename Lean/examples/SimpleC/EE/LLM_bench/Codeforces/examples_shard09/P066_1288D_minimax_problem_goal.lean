import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_lib

import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P066_1288D_minimax_problem_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (((Z.shiftl 1 m) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1)) ”
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (((Z.shiftl 1 m) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1)) ”
)

noncomputable def feasible_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (((Z.shiftl 1 m) - 1) <= INT_MAX) ”

noncomputable def feasible_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1)) ”

noncomputable def feasible_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 m) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 m)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (m <= 31) ” &&
  “ ((0 : Int) <= m) ”
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 m) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 m)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (m <= 31) ” &&
  “ ((0 : Int) <= m) ”
)

noncomputable def feasible_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 m) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def feasible_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 m)) ”

noncomputable def feasible_safety_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= 1) ”

noncomputable def feasible_safety_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (m <= 31) ”

noncomputable def feasible_safety_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= m) ”

noncomputable def feasible_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "full" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  ((( &( "s" ) )) # Int |->_)
  ** ((( &( "full" ) )) # Int |-> (((Z.shiftl 1 m) - 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (s) ((-1)) (reps)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def feasible_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (s) ((-1)) (reps)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def feasible_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  ((( &( "mask" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "mask" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= m)) (PreH20 : ((0 : Int) <= ((i * m) + j))) (PreH21 : (((i * m) + j) <= (n * m))) (PreH22 : ((0 : Int) <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Int) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps)) (PreH26 : (RowMaskPrefix rows x i j mask)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (((i * m) + j) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((i * m) + j)) ”

noncomputable def feasible_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= m)) (PreH20 : ((0 : Int) <= ((i * m) + j))) (PreH21 : (((i * m) + j) <= (n * m))) (PreH22 : ((0 : Int) <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Int) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps)) (PreH26 : (RowMaskPrefix rows x i j mask)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((i * m) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i * m)) ”

noncomputable def feasible_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 j) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 j)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 j) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 j)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (j <= 31) ” &&
  “ ((0 : Int) <= j) ”
)

noncomputable def feasible_safety_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.shiftl 1 j) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def feasible_safety_wit_15_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 j)) ”

noncomputable def feasible_safety_wit_15_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= 1) ”

noncomputable def feasible_safety_wit_15_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (j <= 31) ”

noncomputable def feasible_safety_wit_15_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= j) ”

noncomputable def feasible_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> ((Z.lor mask (Z.shiftl 1 j))))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def feasible_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> ((Z.lor mask (Z.shiftl 1 j))))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def feasible_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= m)) (PreH20 : ((0 : Int) <= ((i * m) + j))) (PreH21 : (((i * m) + j) <= (n * m))) (PreH22 : ((0 : Int) <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Int) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps)) (PreH26 : (RowMaskPrefix rows x i j mask)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mask" ) )) # Int |-> (mask))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (mask) (i) (reps)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (mask) (i) (reps)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def feasible_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  ((( &( "s" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) >= (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((( &( "u" ) )) # Int |->_)
  ** (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |->_)
  ** ((bj) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
|--
  “ (((Znth s reps (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth s reps (0 : Int)) + 1)) ”

noncomputable def feasible_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |->_)
  ** ((bj) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
|--
  “ (((Znth u reps (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth u reps (0 : Int)) + 1)) ”

noncomputable def feasible_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |-> (((Znth u reps (0 : Int)) + 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def feasible_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) < (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((s + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (s + 1)) ”

noncomputable def feasible_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) < (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth u reps (0 : Int)) < (0 : Int))) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= full_2)) (PreH19 : ((0 : Int) <= u)) (PreH20 : (u <= (full_2 + 1))) (PreH21 : (((@Zlength Int) (reps)) = 256)) (PreH22 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH23 : ((Znth s reps (0 : Int)) < n)) (PreH24 : (RepresentativePrefix rows x m n reps)) (PreH25 : (NoCoverPrefix reps full_2 s u)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def feasible_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth u reps (0 : Int)) < (0 : Int))) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= full_2)) (PreH19 : ((0 : Int) <= u)) (PreH20 : (u <= (full_2 + 1))) (PreH21 : (((@Zlength Int) (reps)) = 256)) (PreH22 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH23 : ((Znth s reps (0 : Int)) < n)) (PreH24 : (RepresentativePrefix rows x m n reps)) (PreH25 : (NoCoverPrefix reps full_2 s u)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) ≠ full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((u + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (u + 1)) ”

noncomputable def feasible_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) ≠ full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** ((( &( "s" ) )) # Int |-> (s))
  ** ((( &( "u" ) )) # Int |-> (u))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def feasible_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "full" ) )) # Int |-> (full_2))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def feasible_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (((Z.shiftl 1 m) - 1) = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= ((Z.shiftl 1 m) - 1)) ” &&
  “ (((Z.shiftl 1 m) - 1) <= 255) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((Z.shiftl 1 m) - 1) + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q reps (0 : Int)) = (-1))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (rep : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : ((0 : Int) <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) ,
  (intArray.full_shape rep 256)
|--
  EX reps : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ ((0 : Int) <= ((Z.shiftl 1 m) - 1)) ” &&
  “ (((Z.shiftl 1 m) - 1) <= 255) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (((Z.shiftl 1 m) - 1) + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (0 : Int))) -> ((Znth q reps (0 : Int)) = (-1))) ”
  &&  (intArray.full rep 256 reps)
)

noncomputable def feasible_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (s) ((-1)) (reps)))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (s + 1))) -> ((Znth q reps_2 (0 : Int)) = (-1))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < (s + 1))) -> ((Znth q ((@replace_Znth Int) (s) ((-1)) (reps)) (0 : Int)) = (-1))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (s) ((-1)) (reps)))) = 256) ”
  &&  emp
)

noncomputable def feasible_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q < (s + 1))) -> ((Znth q ((@replace_Znth Int) (s) ((-1)) (reps)) (0 : Int)) = (-1)))

noncomputable def feasible_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (s) ((-1)) (reps)))) = 256)

noncomputable def feasible_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m (0 : Int) reps_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < (0 : Int)))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < (0 : Int)))) ” &&
  “ (RepresentativePrefix rows x m (0 : Int) reps) ”
  &&  emp
)

noncomputable def feasible_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < (0 : Int))))

noncomputable def feasible_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (RepresentativePrefix rows x m (0 : Int) reps)

noncomputable def feasible_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ ((0 : Int) <= ((i * m) + (0 : Int))) ” &&
  “ (((i * m) + (0 : Int)) <= (n * m)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps_2) ” &&
  “ (RowMaskPrefix rows x i (0 : Int) (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < i))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  TT && emp 
|--
  “ (RowMaskPrefix rows x i (0 : Int) (0 : Int)) ” &&
  “ (((i * m) + (0 : Int)) <= (n * m)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (RowMaskPrefix rows x i (0 : Int) (0 : Int))

noncomputable def feasible_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((i * m) + (0 : Int)) <= (n * m))

noncomputable def feasible_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ ((0 : Int) <= ((i * m) + (j + 1))) ” &&
  “ (((i * m) + (j + 1)) <= (n * m)) ” &&
  “ ((0 : Int) <= (Z.lor mask (Z.shiftl 1 j))) ” &&
  “ ((Z.lor mask (Z.shiftl 1 j)) <= full_2) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps_2) ” &&
  “ (RowMaskPrefix rows x i (j + 1) (Z.lor mask (Z.shiftl 1 j))) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < i))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (RowMaskPrefix rows x i (j + 1) (Z.lor mask (Z.shiftl 1 j))) ” &&
  “ ((Z.lor mask (Z.shiftl 1 j)) <= ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= (Z.lor mask (Z.shiftl 1 j))) ” &&
  “ (((i * m) + (j + 1)) <= (n * m)) ”
  &&  (intArray2.full a n m rows)
)

noncomputable def feasible_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (RowMaskPrefix rows x i (j + 1) (Z.lor mask (Z.shiftl 1 j))) ”

noncomputable def feasible_entail_wit_5_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ ((Z.lor mask (Z.shiftl 1 j)) <= ((Z.shiftl 1 m) - 1)) ”

noncomputable def feasible_entail_wit_5_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ ((0 : Int) <= (Z.lor mask (Z.shiftl 1 j))) ”

noncomputable def feasible_entail_wit_5_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (((i * m) + (j + 1)) <= (n * m)) ”

noncomputable def feasible_entail_wit_5_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  (intArray2.full a n m rows)

noncomputable def feasible_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= m) ” &&
  “ ((0 : Int) <= ((i * m) + (j + 1))) ” &&
  “ (((i * m) + (j + 1)) <= (n * m)) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask <= full_2) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps_2) ” &&
  “ (RowMaskPrefix rows x i (j + 1) mask) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < i))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (RowMaskPrefix rows x i (j + 1) mask) ” &&
  “ (((i * m) + (j + 1)) <= (n * m)) ”
  &&  (intArray2.full a n m rows)
)

noncomputable def feasible_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (RowMaskPrefix rows x i (j + 1) mask) ”

noncomputable def feasible_entail_wit_5_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  “ (((i * m) + (j + 1)) <= (n * m)) ”

noncomputable def feasible_entail_wit_5_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int))) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : ((0 : Int) <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH15 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH17 : ((0 : Int) <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : ((0 : Int) <= i)) (PreH20 : (i < n)) (PreH21 : ((0 : Int) <= j)) (PreH22 : (j <= m)) (PreH23 : ((0 : Int) <= ((i * m) + j))) (PreH24 : (((i * m) + j) <= (n * m))) (PreH25 : ((0 : Int) <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Int) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps)) (PreH29 : (RowMaskPrefix rows x i j mask)) (PreH30 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
|--
  (intArray2.full a n m rows)

noncomputable def feasible_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 ((@replace_Znth Int) (mask) (i) (reps)))
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m (i + 1) reps_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < (i + 1)))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q ((@replace_Znth Int) (mask) (i) (reps)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (mask) (i) (reps)) (0 : Int)) < (i + 1)))) ” &&
  “ (RepresentativePrefix rows x m (i + 1) ((@replace_Znth Int) (mask) (i) (reps))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (mask) (i) (reps)))) = 256) ”
  &&  emp
)

noncomputable def feasible_entail_wit_6_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q ((@replace_Znth Int) (mask) (i) (reps)) (0 : Int))) ∧ ((Znth q ((@replace_Znth Int) (mask) (i) (reps)) (0 : Int)) < (i + 1))))

noncomputable def feasible_entail_wit_6_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (RepresentativePrefix rows x m (i + 1) ((@replace_Znth Int) (mask) (i) (reps)))

noncomputable def feasible_entail_wit_6_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (mask) (i) (reps)))) = 256)

noncomputable def feasible_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m (i + 1) reps_2) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < (i + 1)))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < (i + 1)))) ” &&
  “ (RepresentativePrefix rows x m (i + 1) reps) ”
  &&  emp
)

noncomputable def feasible_entail_wit_6_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < (i + 1))))

noncomputable def feasible_entail_wit_6_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) >= (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (RepresentativePrefix rows x m (i + 1) reps)

noncomputable def feasible_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 (0 : Int) (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  TT && emp 
|--
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ” &&
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (0 : Int) (0 : Int)) ” &&
  “ (RepresentativePrefix rows x m n reps) ”
  &&  emp
)

noncomputable def feasible_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))

noncomputable def feasible_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (0 : Int) (0 : Int))

noncomputable def feasible_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps)) (PreH20 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (RepresentativePrefix rows x m n reps)

noncomputable def feasible_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) >= (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps_2 (0 : Int))) ” &&
  “ ((Znth s reps_2 (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 s (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 (s + 1) (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (s + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (s + 1) (0 : Int))

noncomputable def feasible_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) < (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= (s + 1)) ” &&
  “ ((s + 1) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 (s + 1) (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) < (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (s + 1) (0 : Int)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth s reps (0 : Int)) < (0 : Int))) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= (full_2 + 1))) (PreH19 : (((@Zlength Int) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps)) (PreH21 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH22 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) (s + 1) (0 : Int))

noncomputable def feasible_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth u reps (0 : Int)) < (0 : Int))) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= full_2)) (PreH19 : ((0 : Int) <= u)) (PreH20 : (u <= (full_2 + 1))) (PreH21 : (((@Zlength Int) (reps)) = 256)) (PreH22 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH23 : ((Znth s reps (0 : Int)) < n)) (PreH24 : (RepresentativePrefix rows x m n reps)) (PreH25 : (NoCoverPrefix reps full_2 s u)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps_2 (0 : Int))) ” &&
  “ ((Znth s reps_2 (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 s (u + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth u reps (0 : Int)) < (0 : Int))) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= full_2)) (PreH19 : ((0 : Int) <= u)) (PreH20 : (u <= (full_2 + 1))) (PreH21 : (((@Zlength Int) (reps)) = 256)) (PreH22 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH23 : ((Znth s reps (0 : Int)) < n)) (PreH24 : (RepresentativePrefix rows x m n reps)) (PreH25 : (NoCoverPrefix reps full_2 s u)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) s (u + 1)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth u reps (0 : Int)) < (0 : Int))) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= s)) (PreH18 : (s <= full_2)) (PreH19 : ((0 : Int) <= u)) (PreH20 : (u <= (full_2 + 1))) (PreH21 : (((@Zlength Int) (reps)) = 256)) (PreH22 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH23 : ((Znth s reps (0 : Int)) < n)) (PreH24 : (RepresentativePrefix rows x m n reps)) (PreH25 : (NoCoverPrefix reps full_2 s u)) (PreH26 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) s (u + 1))

noncomputable def feasible_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) ≠ full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= (u + 1)) ” &&
  “ ((u + 1) <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps_2 (0 : Int))) ” &&
  “ ((Znth s reps_2 (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps_2) ” &&
  “ (NoCoverPrefix reps_2 full_2 s (u + 1)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps_2 (0 : Int))) ∧ ((Znth q reps_2 (0 : Int)) < n))) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) ≠ full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) s (u + 1)) ”
  &&  emp
)

noncomputable def feasible_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) ≠ full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1) s (u + 1))

noncomputable def feasible_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX reps_2 : (List Int),
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ¬((FeasibleAtThreshold rows x)) ”
  &&  (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  TT && emp 
|--
  “ ¬((FeasibleAtThreshold rows x)) ”
  &&  emp
)

noncomputable def feasible_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s > full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ¬((FeasibleAtThreshold rows x))

noncomputable def feasible_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |-> (((Znth u reps (0 : Int)) + 1)))
  ** (intArray2.full a n m rows)
|--
  EX reps_2 : (List Int), EX i : Int, EX j : Int,
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (1 = 1) ” &&
  “ (PairAtLeast rows x i j) ”
  &&  (intArray.full bi 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
) ∨
(
forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (n : Int) (m : Int) (x : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((Znth u reps (0 : Int)) + 1) <= INT_MAX)) (PreH2 : (((Znth s reps (0 : Int)) + 1) <= INT_MAX)) (PreH3 : (((Znth u reps (0 : Int)) + 1) >= INT_MIN)) (PreH4 : (((Znth s reps (0 : Int)) + 1) >= INT_MIN)) (PreH5 : ((Z.lor s u) = full_2)) (PreH6 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH7 : (u <= full_2)) (PreH8 : (Pre rows)) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : ((0 : Int) <= x)) (PreH14 : (x <= 1000000000)) (PreH15 : (n = ((@Zlength (List Int)) (rows)))) (PreH16 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH17 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH18 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH19 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH20 : ((0 : Int) <= full_2)) (PreH21 : (full_2 <= 255)) (PreH22 : ((0 : Int) <= s)) (PreH23 : (s <= full_2)) (PreH24 : ((0 : Int) <= u)) (PreH25 : (u <= (full_2 + 1))) (PreH26 : (((@Zlength Int) (reps)) = 256)) (PreH27 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH28 : ((Znth s reps (0 : Int)) < n)) (PreH29 : (RepresentativePrefix rows x m n reps)) (PreH30 : (NoCoverPrefix reps full_2 s u)) (PreH31 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |-> (((Znth u reps (0 : Int)) + 1)))
|--
  EX i : Int, EX j : Int,
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (PairAtLeast rows x i j) ”
  &&  (intArray.full bi 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((j + 1) :: (@List.nil Int)))
)

noncomputable def feasible_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (s <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q < s)) -> ((Znth q reps (0 : Int)) = (-1))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i rep s (0 : Int) 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j < m)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= m)) (PreH20 : ((0 : Int) <= ((i * m) + j))) (PreH21 : (((i * m) + j) <= (n * m))) (PreH22 : ((0 : Int) <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Int) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps)) (PreH26 : (RowMaskPrefix rows x i j mask)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (j < m) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ ((0 : Int) <= ((i * m) + j)) ” &&
  “ (((i * m) + j) <= (n * m)) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask <= full_2) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps) ” &&
  “ (RowMaskPrefix rows x i j mask) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i))) ”
  &&  (((a + (((i * m) + j) * sizeof(INT)))) # Int |-> (((@Znth Int) (j) ((Znth i rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (a + ((i * m) * sizeof(INT))) j (0 : Int) m (Znth i rows __default))
  ** (intArray2.missing_i a i (0 : Int) n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (j >= m)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= j)) (PreH19 : (j <= m)) (PreH20 : ((0 : Int) <= ((i * m) + j))) (PreH21 : (((i * m) + j) <= (n * m))) (PreH22 : ((0 : Int) <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Int) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps)) (PreH26 : (RowMaskPrefix rows x i j mask)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (j >= m) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ ((0 : Int) <= ((i * m) + j)) ” &&
  “ (((i * m) + j) <= (n * m)) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask <= full_2) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps) ” &&
  “ (RowMaskPrefix rows x i j mask) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i))) ”
  &&  (((rep + (mask * sizeof(INT)))) # Int |-> ((Znth mask reps (0 : Int))))
  ** (intArray.missing_i rep mask (0 : Int) 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (i : Int) (j : Int) (mask : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth mask reps (0 : Int)) < (0 : Int))) (PreH2 : (j >= m)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH13 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH15 : ((0 : Int) <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= j)) (PreH20 : (j <= m)) (PreH21 : ((0 : Int) <= ((i * m) + j))) (PreH22 : (((i * m) + j) <= (n * m))) (PreH23 : ((0 : Int) <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Int) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps)) (PreH27 : (RowMaskPrefix rows x i j mask)) (PreH28 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Znth mask reps (0 : Int)) < (0 : Int)) ” &&
  “ (j >= m) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= m) ” &&
  “ ((0 : Int) <= ((i * m) + j)) ” &&
  “ (((i * m) + j) <= (n * m)) ” &&
  “ ((0 : Int) <= mask) ” &&
  “ (mask <= full_2) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (RepresentativePrefix rows x m i reps) ” &&
  “ (RowMaskPrefix rows x i j mask) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < i))) ”
  &&  (((rep + (mask * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i rep mask (0 : Int) 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (s <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= (full_2 + 1))) (PreH18 : (((@Zlength Int) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps)) (PreH20 : (NoCoverPrefix reps full_2 s (0 : Int))) (PreH21 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (s <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (RepresentativePrefix rows x m n reps) ” &&
  “ (NoCoverPrefix reps full_2 s (0 : Int)) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int |-> ((Znth s reps (0 : Int))))
  ** (intArray.missing_i rep s (0 : Int) 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (u <= full_2)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : ((0 : Int) <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH12 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH14 : ((0 : Int) <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : ((0 : Int) <= s)) (PreH17 : (s <= full_2)) (PreH18 : ((0 : Int) <= u)) (PreH19 : (u <= (full_2 + 1))) (PreH20 : (((@Zlength Int) (reps)) = 256)) (PreH21 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH22 : ((Znth s reps (0 : Int)) < n)) (PreH23 : (RepresentativePrefix rows x m n reps)) (PreH24 : (NoCoverPrefix reps full_2 s u)) (PreH25 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ (u <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps (0 : Int))) ” &&
  “ ((Znth s reps (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps) ” &&
  “ (NoCoverPrefix reps full_2 s u) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ”
  &&  (((rep + (u * sizeof(INT)))) # Int |-> ((Znth u reps (0 : Int))))
  ** (intArray.missing_i rep u (0 : Int) 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)

noncomputable def feasible_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
  ** (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  “ ((Z.lor s u) = full_2) ” &&
  “ ((Znth u reps (0 : Int)) >= (0 : Int)) ” &&
  “ (u <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps (0 : Int))) ” &&
  “ ((Znth s reps (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps) ” &&
  “ (NoCoverPrefix reps full_2 s u) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ”
  &&  (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
  ** (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)

noncomputable def feasible_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  ((bi) # Int |->_)
  ** ((bj) # Int |->_)
  ** (intArray.full rep 256 reps)
  ** (intArray2.full a n m rows)
|--
  “ ((Z.lor s u) = full_2) ” &&
  “ ((Znth u reps (0 : Int)) >= (0 : Int)) ” &&
  “ (u <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps (0 : Int))) ” &&
  “ ((Znth s reps (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps) ” &&
  “ (NoCoverPrefix reps full_2 s u) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int |-> ((Znth s reps (0 : Int))))
  ** (intArray.missing_i rep s (0 : Int) 256 reps)
  ** ((bi) # Int |->_)
  ** ((bj) # Int |->_)
  ** (intArray2.full a n m rows)

noncomputable def feasible_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (a : Int) (n : Int) (m : Int) (x : Int) (rep : Int) (bi : Int) (bj : Int) (reps : (List Int)) (full_2 : Int) (s : Int) (u : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps (0 : Int)) >= (0 : Int))) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (List Int)) (rows)))) (PreH12 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH13 : (((@Zlength (Option Int)) (old_bi)) = 1)) (PreH14 : (((@Zlength (Option Int)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1))) (PreH16 : ((0 : Int) <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : ((0 : Int) <= s)) (PreH19 : (s <= full_2)) (PreH20 : ((0 : Int) <= u)) (PreH21 : (u <= (full_2 + 1))) (PreH22 : (((@Zlength Int) (reps)) = 256)) (PreH23 : ((0 : Int) <= (Znth s reps (0 : Int)))) (PreH24 : ((Znth s reps (0 : Int)) < n)) (PreH25 : (RepresentativePrefix rows x m n reps)) (PreH26 : (NoCoverPrefix reps full_2 s u)) (PreH27 : forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n)))) ,
  (intArray.full rep 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |->_)
  ** (intArray2.full a n m rows)
|--
  “ ((Z.lor s u) = full_2) ” &&
  “ ((Znth u reps (0 : Int)) >= (0 : Int)) ” &&
  “ (u <= full_2) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x <= 1000000000) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (old_bi)) = 1) ” &&
  “ (((@Zlength (Option Int)) (old_bj)) = 1) ” &&
  “ (full_2 = ((Z.shiftl 1 m) - 1)) ” &&
  “ ((0 : Int) <= full_2) ” &&
  “ (full_2 <= 255) ” &&
  “ ((0 : Int) <= s) ” &&
  “ (s <= full_2) ” &&
  “ ((0 : Int) <= u) ” &&
  “ (u <= (full_2 + 1)) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ ((0 : Int) <= (Znth s reps (0 : Int))) ” &&
  “ ((Znth s reps (0 : Int)) < n) ” &&
  “ (RepresentativePrefix rows x m n reps) ” &&
  “ (NoCoverPrefix reps full_2 s u) ” &&
  “ forall (q : Int), ((((0 : Int) <= q) ∧ (q <= full_2)) -> (((-1) <= (Znth q reps (0 : Int))) ∧ ((Znth q reps (0 : Int)) < n))) ”
  &&  (((rep + (u * sizeof(INT)))) # Int |-> ((Znth u reps (0 : Int))))
  ** (intArray.missing_i rep u (0 : Int) 256 reps)
  ** ((bi) # Int |-> (((Znth s reps (0 : Int)) + 1)))
  ** ((bj) # Int |->_)
  ** (intArray2.full a n m rows)

noncomputable def feasible_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (bi : Int) (bj : Int) ,
  (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  ((bi) # Int |->_)
  ** ((bj) # Int |->_)
) ∨
(
forall (old_bi : (List (Option Int))) (old_bj : (List (Option Int))) (bi : Int) (bj : Int) ,
  (intArray.mixed_full bi 1 old_bi)
  ** (intArray.mixed_full bj 1 old_bj)
|--
  EX x : Int, EX x_2 : Int,
  ((bj) # Int |-> (x_2))
  ** ((bi) # Int |-> (x))
)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (rows)))) (PreH7 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (rows)))) (PreH7 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (rows)))) (PreH7 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  ((bi) # Int |->_)
  ** ((bj) # Int |->_)
  ** ((( &( "hi" ) )) # Int |-> (1000000000))
  ** ((( &( "lo" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((INT_MIN) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((((hi - lo) + 1) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((hi - lo) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((hi - lo) + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ False ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
) ∨
(
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”
)

noncomputable def solver_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((INT_MIN) <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo >= hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH2 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH3 : (lo = (0 : Int))) (PreH4 : (lo >= hi)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= 1000000000)) (PreH16 : ((0 : Int) <= cur_i)) (PreH17 : (cur_i < n)) (PreH18 : ((0 : Int) <= cur_j)) (PreH19 : (cur_j < n)) (PreH20 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (rows)))) (PreH7 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  ((bi) # Int |-> (1))
  ** ((bj) # Int |-> (1))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
|--
  EX cur_i : Int, EX cur_j : Int,
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows (0 : Int) 1000000000 cur_i cur_j) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength (List Int)) (rows)))) (PreH9 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  ((bi) # Int |-> (1))
  ** ((bj) # Int |-> (1))
  ** (intArray.full_shape rep 256)
|--
  EX cur_i : Int, EX cur_j : Int,
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows (0 : Int) 1000000000 cur_i cur_j) ”
  &&  (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
)

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  EX reps_2 : (List Int),
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (retval = (0 : Int)) ” &&
  “ ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2)))) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (retval = (0 : Int)) ” &&
  “ ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2)))) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (retval = 1) ” &&
  “ (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  EX reps_2 : (List Int), EX i : Int, EX j : Int,
  “ (((@Zlength Int) (reps_2)) = 256) ” &&
  “ (retval = 1) ” &&
  “ (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps_2)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  ((bi) # Int |-> ((Znth (0 : Int) ((i + 1) :: (@List.nil Int)) (0 : Int))))
  ** ((bj) # Int |-> ((Znth (0 : Int) ((j + 1) :: (@List.nil Int)) (0 : Int))))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
|--
  EX cur_i_2 : Int, EX cur_j_2 : Int,
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i_2) ” &&
  “ (cur_i_2 < n) ” &&
  “ ((0 : Int) <= cur_j_2) ” &&
  “ (cur_j_2 < n) ” &&
  “ (SolverSearchMeaning rows (lo + (Z.quot ((hi - lo) + 1) 2)) hi cur_i_2 cur_j_2) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i_2 + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j_2 + 1) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth (0 : Int) ((j + 1) :: (@List.nil Int)) (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (0 : Int) ((i + 1) :: (@List.nil Int)) (0 : Int)) <= INT_MAX)) (PreH3 : ((Znth (0 : Int) ((j + 1) :: (@List.nil Int)) (0 : Int)) >= INT_MIN)) (PreH4 : ((Znth (0 : Int) ((i + 1) :: (@List.nil Int)) (0 : Int)) >= INT_MIN)) (PreH5 : (((@Zlength Int) (reps)) = 256)) (PreH6 : (retval = 1)) (PreH7 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH8 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH9 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH10 : (lo < hi)) (PreH11 : (Pre rows)) (PreH12 : (1 <= n)) (PreH13 : (n <= 300000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 8)) (PreH16 : (n = ((@Zlength (List Int)) (rows)))) (PreH17 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH19 : ((0 : Int) <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi <= 1000000000)) (PreH22 : ((0 : Int) <= cur_i)) (PreH23 : (cur_i < n)) (PreH24 : ((0 : Int) <= cur_j)) (PreH25 : (cur_j < n)) (PreH26 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH27 : (retval ≠ (0 : Int))) ,
  ((bi) # Int |-> ((Znth (0 : Int) ((i + 1) :: (@List.nil Int)) (0 : Int))))
  ** ((bj) # Int |-> ((Znth (0 : Int) ((j + 1) :: (@List.nil Int)) (0 : Int))))
  ** (intArray.full rep 256 reps)
|--
  EX cur_i_2 : Int, EX cur_j_2 : Int,
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i_2) ” &&
  “ (cur_i_2 < n) ” &&
  “ ((0 : Int) <= cur_j_2) ” &&
  “ (cur_j_2 < n) ” &&
  “ (SolverSearchMeaning rows (lo + (Z.quot ((hi - lo) + 1) 2)) hi cur_i_2 cur_j_2) ”
  &&  (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i_2 + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j_2 + 1) :: (@List.nil Int)))
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  EX cur_i_2 : Int, EX cur_j_2 : Int,
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i_2) ” &&
  “ (cur_i_2 < n) ” &&
  “ ((0 : Int) <= cur_j_2) ” &&
  “ (cur_j_2 < n) ” &&
  “ (SolverSearchMeaning rows lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) cur_i_2 cur_j_2) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i_2 + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j_2 + 1) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (rep : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.full rep 256 reps)
|--
  EX cur_i_2 : Int, EX cur_j_2 : Int,
  “ (((cur_j + 1) :: (@List.nil Int)) = ((cur_j_2 + 1) :: (@List.nil Int))) ” &&
  “ (((cur_i + 1) :: (@List.nil Int)) = ((cur_i_2 + 1) :: (@List.nil Int))) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1)) ” &&
  “ (((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i_2) ” &&
  “ (cur_i_2 < n) ” &&
  “ ((0 : Int) <= cur_j_2) ” &&
  “ (cur_j_2 < n) ” &&
  “ (SolverSearchMeaning rows lo ((lo + (Z.quot ((hi - lo) + 1) 2)) - 1) cur_i_2 cur_j_2) ”
  &&  (intArray.full_shape rep 256)
)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (0 : Int) i j)) (PreH4 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH6 : (lo = (0 : Int))) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows)) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (List Int)) (rows)))) (PreH14 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH16 : ((0 : Int) <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : ((0 : Int) <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : ((0 : Int) <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.full bi 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
|--
  EX out : (Int × Int),
  “ (Spec rows out) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full bj 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (rep : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (0 : Int) i j)) (PreH4 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH6 : (lo = (0 : Int))) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows)) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (List Int)) (rows)))) (PreH14 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH16 : ((0 : Int) <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : ((0 : Int) <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : ((0 : Int) <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.full rep 256 reps)
|--
  EX out : (Int × Int),
  “ (((j + 1) :: (@List.nil Int)) = (((@Prod.snd Int Int) (out)) :: (@List.nil Int))) ” &&
  “ (((i + 1) :: (@List.nil Int)) = (((@Prod.fst Int Int) (out)) :: (@List.nil Int))) ” &&
  “ (Spec rows out) ”
  &&  (intArray.full_shape rep 256)
)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (0 : Int)))) (PreH4 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH6 : (lo = (0 : Int))) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows)) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (List Int)) (rows)))) (PreH14 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH16 : ((0 : Int) <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : ((0 : Int) <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : ((0 : Int) <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
|--
  EX out : (Int × Int),
  “ (Spec rows out) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full bj 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (0 : Int)))) (PreH4 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH6 : (lo = (0 : Int))) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows)) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (List Int)) (rows)))) (PreH14 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH16 : ((0 : Int) <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : ((0 : Int) <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : ((0 : Int) <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
  ** (intArray.full rep 256 reps)
|--
  EX out : (Int × Int),
  “ (Spec rows out) ”
  &&  (intArray.full_shape rep 256)
  ** (intArray.full bi 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full bj 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
)

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo ≠ (0 : Int))) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (List Int)) (rows)))) (PreH9 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : ((0 : Int) <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : ((0 : Int) <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  EX out : (Int × Int),
  “ (Spec rows out) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 (((@Prod.fst Int Int) (out)) :: (@List.nil Int)))
  ** (intArray.full bj 1 (((@Prod.snd Int Int) (out)) :: (@List.nil Int)))
) ∨
(
forall (rows : (List (List Int))) (n : Int) (m : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo ≠ (0 : Int))) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (List Int)) (rows)))) (PreH9 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : ((0 : Int) <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : ((0 : Int) <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  TT && emp 
|--
  EX out : (Int × Int),
  “ (((cur_j + 1) :: (@List.nil Int)) = (((@Prod.snd Int Int) (out)) :: (@List.nil Int))) ” &&
  “ (((cur_i + 1) :: (@List.nil Int)) = (((@Prod.fst Int Int) (out)) :: (@List.nil Int))) ” &&
  “ (Spec rows out) ”
  &&  emp
)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (Pre rows)) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (rows)))) (PreH7 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) ,
  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
|--
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= m) ∧ (m <= 8))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ”
  &&  (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo < hi)) (PreH2 : (Pre rows)) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (List Int)) (rows)))) (PreH8 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH10 : ((0 : Int) <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : ((0 : Int) <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : ((0 : Int) <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH2 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH3 : (lo < hi)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 1000000000)) (PreH15 : ((0 : Int) <= cur_i)) (PreH16 : (cur_i < n)) (PreH17 : ((0 : Int) <= cur_j)) (PreH18 : (cur_j < n)) (PreH19 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”
) ∨
(
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows)) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (List Int)) (rows)))) (PreH20 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH22 : ((0 : Int) <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : ((0 : Int) <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : ((0 : Int) <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ”
)

noncomputable def solver_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows)) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (List Int)) (rows)))) (PreH20 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH22 : ((0 : Int) <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : ((0 : Int) <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : ((0 : Int) <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ”

noncomputable def solver_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows)) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (List Int)) (rows)))) (PreH20 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH22 : ((0 : Int) <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : ((0 : Int) <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : ((0 : Int) <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ”

noncomputable def solver_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH2 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH3 : (lo < hi)) (PreH4 : (Pre rows)) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (n = ((@Zlength (List Int)) (rows)))) (PreH10 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH12 : ((0 : Int) <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 1000000000)) (PreH15 : ((0 : Int) <= cur_i)) (PreH16 : (cur_i < n)) (PreH17 : ((0 : Int) <= cur_j)) (PreH18 : (cur_j < n)) (PreH19 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= (lo + (Z.quot ((hi - lo) + 1) 2))) ” &&
  “ ((lo + (Z.quot ((hi - lo) + 1) 2)) <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_3_pure (programVariables := programVariables) -> solver_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_4_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((cur_j + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((cur_i + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((j + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((i + 1) :: (@List.nil Int)))) = 1) ”
) ∨
(
forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength Int) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH14 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows)) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (List Int)) (rows)))) (PreH23 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : ((0 : Int) <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : ((0 : Int) <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH33 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((i + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((j + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((cur_i + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((cur_j + 1) :: (@List.nil Int)))) = 1) ”
)

noncomputable def solver_partial_solve_wit_4_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength Int) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH14 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows)) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (List Int)) (rows)))) (PreH23 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : ((0 : Int) <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : ((0 : Int) <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH33 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((i + 1) :: (@List.nil Int)))) = 1) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength Int) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH14 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows)) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (List Int)) (rows)))) (PreH23 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : ((0 : Int) <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : ((0 : Int) <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH33 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((j + 1) :: (@List.nil Int)))) = 1) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength Int) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH14 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows)) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (List Int)) (rows)))) (PreH23 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : ((0 : Int) <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : ((0 : Int) <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH33 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((cur_i + 1) :: (@List.nil Int)))) = 1) ”

noncomputable def solver_partial_solve_wit_4_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (Z.quot ((hi - lo) + 1) 2)) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot ((hi - lo) + 1) 2)) >= INT_MIN)) (PreH11 : (((@Zlength Int) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH14 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows)) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (List Int)) (rows)))) (PreH23 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH25 : ((0 : Int) <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : ((0 : Int) <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : ((0 : Int) <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH33 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot ((hi - lo) + 1) 2))))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "rep" ) )) # Ptr |-> (rep))
  ** ((( &( "bi" ) )) # Ptr |-> (bi))
  ** ((( &( "bj" ) )) # Ptr |-> (bj))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((cur_j + 1) :: (@List.nil Int)))) = 1) ”

noncomputable def solver_partial_solve_wit_4_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) (i : Int) (j : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j)) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval ≠ (0 : Int))) ,
  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (((i + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((j + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((cur_i + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (((cur_j + 1) :: (@List.nil Int)))) = 1) ” &&
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (retval = 1) ” &&
  “ (PairAtLeast rows (lo + (Z.quot ((hi - lo) + 1) 2)) i j) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  (intArray.full ( &( "ci" ) ) 1 ((i + 1) :: (@List.nil Int)))
  ** (intArray.full ( &( "cj" ) ) 1 ((j + 1) :: (@List.nil Int)))
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_4_pure (programVariables := programVariables) -> solver_partial_solve_wit_4_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (ci_cells : (List (Option Int))) (cj_cells : (List (Option Int))) (retval : Int) (reps : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (reps)) = 256)) (PreH2 : (retval = (0 : Int))) (PreH3 : ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2))))) (PreH4 : (((@Zlength (Option Int)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (Option Int)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows)) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (List Int)) (rows)))) (PreH13 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH15 : ((0 : Int) <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : ((0 : Int) <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : ((0 : Int) <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j)) (PreH23 : (retval = (0 : Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (((@Zlength Int) (reps)) = 256) ” &&
  “ (retval = (0 : Int)) ” &&
  “ ¬((FeasibleAtThreshold rows (lo + (Z.quot ((hi - lo) + 1) 2)))) ” &&
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ” &&
  “ (lo < hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ” &&
  “ (retval = (0 : Int)) ”
  &&  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full rep 256 reps)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (lo = (0 : Int))) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows)) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (List Int)) (rows)))) (PreH9 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH11 : ((0 : Int) <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : ((0 : Int) <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : ((0 : Int) <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
|--
  “ (lo = (0 : Int)) ” &&
  “ (lo >= hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ”
  &&  (intArray.full bi 1 ((cur_i + 1) :: (@List.nil Int)))
  ** (intArray.full bj 1 ((cur_j + 1) :: (@List.nil Int)))
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (rows : (List (List Int))) (a : Int) (n : Int) (m : Int) (rep : Int) (bi : Int) (bj : Int) (cur_i : Int) (cur_j : Int) (lo : Int) (hi : Int) (bi_cells : (List (Option Int))) (bj_cells : (List (Option Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength (Option Int)) (bi_cells)) = 1)) (PreH2 : (((@Zlength (Option Int)) (bj_cells)) = 1)) (PreH3 : (lo = (0 : Int))) (PreH4 : (lo >= hi)) (PreH5 : (Pre rows)) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (n = ((@Zlength (List Int)) (rows)))) (PreH11 : (m = ((@Zlength Int) ((Znth (0 : Int) rows __default))))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000)))) (PreH13 : ((0 : Int) <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= 1000000000)) (PreH16 : ((0 : Int) <= cur_i)) (PreH17 : (cur_i < n)) (PreH18 : ((0 : Int) <= cur_j)) (PreH19 : (cur_j < n)) (PreH20 : (SolverSearchMeaning rows lo hi cur_i cur_j)) ,
  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
  ** (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
|--
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ (((@Zlength (Option Int)) (bi_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (bj_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (bi_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (bj_cells)) = 1) ” &&
  “ (lo = (0 : Int)) ” &&
  “ (lo >= hi) ” &&
  “ (Pre rows) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 8) ” &&
  “ (n = ((@Zlength (List Int)) (rows))) ” &&
  “ (m = ((@Zlength Int) ((Znth (0 : Int) rows __default)))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (n * m))) -> (((0 : Int) <= (Znth k ((@List.flatten Int) (rows)) (0 : Int))) ∧ ((Znth k ((@List.flatten Int) (rows)) (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= 1000000000) ” &&
  “ ((0 : Int) <= cur_i) ” &&
  “ (cur_i < n) ” &&
  “ ((0 : Int) <= cur_j) ” &&
  “ (cur_j < n) ” &&
  “ (SolverSearchMeaning rows lo hi cur_i cur_j) ”
  &&  (intArray2.full a n m rows)
  ** (intArray.full_shape rep 256)
  ** (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)

noncomputable def solver_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bi : Int) (bj : Int) ,
  (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
|--
  ((bi) # Int |->_)
  ** ((bj) # Int |->_)
) ∨
(
forall (bi : Int) (bj : Int) ,
  (intArray.undef_full bi 1)
  ** (intArray.undef_full bj 1)
|--
  EX x : Int, EX x_2 : Int,
  ((bj) # Int |-> (x_2))
  ** ((bi) # Int |-> (x))
)

noncomputable def solver_which_implies_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
  ((( &( "ci" ) )) # Int |->_)
  ** ((( &( "cj" ) )) # Int |->_)
|--
  EX ci_cells : (List (Option Int)), EX cj_cells : (List (Option Int)),
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ”
  &&  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
) ∨
(
  ((( &( "ci" ) )) # Int |->_)
  ** ((( &( "cj" ) )) # Int |->_)
|--
  EX ci_cells : (List (Option Int)), EX cj_cells : (List (Option Int)),
  “ (((@Zlength (Option Int)) (ci_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (cj_cells)) = 1) ”
  &&  (intArray.mixed_full ( &( "ci" ) ) 1 ci_cells)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_cells)
)

noncomputable def solver_which_implies_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bi : Int) (bj : Int) (ci_values : (List Int)) (cj_values : (List Int)) (old_is : (List Int)) (old_js : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (ci_values)) = 1)) (PreH2 : (((@Zlength Int) (cj_values)) = 1)) (PreH3 : (((@Zlength Int) (old_is)) = 1)) (PreH4 : (((@Zlength Int) (old_js)) = 1)) ,
  (intArray.full ( &( "ci" ) ) 1 ci_values)
  ** (intArray.full ( &( "cj" ) ) 1 cj_values)
  ** (intArray.full bi 1 old_is)
  ** (intArray.full bj 1 old_js)
|--
  ((( &( "ci" ) )) # Int |-> ((Znth (0 : Int) ci_values (0 : Int))))
  ** ((( &( "cj" ) )) # Int |-> ((Znth (0 : Int) cj_values (0 : Int))))
  ** ((bi) # Int |-> ((Znth (0 : Int) old_is (0 : Int))))
  ** ((bj) # Int |-> ((Znth (0 : Int) old_js (0 : Int))))
) ∨
(
forall (bi : Int) (bj : Int) (ci_values : (List Int)) (cj_values : (List Int)) (old_is : (List Int)) (old_js : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (ci_values)) = 1)) (PreH2 : (((@Zlength Int) (cj_values)) = 1)) (PreH3 : (((@Zlength Int) (old_is)) = 1)) (PreH4 : (((@Zlength Int) (old_js)) = 1)) ,
  (intArray.full ( &( "ci" ) ) 1 ci_values)
  ** (intArray.full ( &( "cj" ) ) 1 cj_values)
  ** (intArray.full bi 1 old_is)
  ** (intArray.full bj 1 old_js)
|--
  ((( &( "ci" ) )) # Int |-> ((Znth (0 : Int) ci_values (0 : Int))))
  ** ((( &( "cj" ) )) # Int |-> ((Znth (0 : Int) cj_values (0 : Int))))
  ** ((bi) # Int |-> ((Znth (0 : Int) old_is (0 : Int))))
  ** ((bj) # Int |-> ((Znth (0 : Int) old_js (0 : Int))))
)

noncomputable def solver_which_implies_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (bi : Int) (bj : Int) (ci_values : (List Int)) (cj_values : (List Int)) (old_is : (List Int)) (old_js : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (ci_values)) = 1)) (PreH2 : (((@Zlength Int) (cj_values)) = 1)) (PreH3 : (((@Zlength Int) (old_is)) = 1)) (PreH4 : (((@Zlength Int) (old_js)) = 1)) ,
  (intArray.full ( &( "ci" ) ) 1 ci_values)
  ** (intArray.full ( &( "cj" ) ) 1 cj_values)
  ** (intArray.full bi 1 old_is)
  ** (intArray.full bj 1 old_js)
|--
  ((( &( "ci" ) )) # Int |-> ((Znth (0 : Int) ci_values (0 : Int))))
  ** ((( &( "cj" ) )) # Int |-> ((Znth (0 : Int) cj_values (0 : Int))))
  ** ((bi) # Int |-> ((Znth (0 : Int) old_is (0 : Int))))
  ** ((bj) # Int |-> ((Znth (0 : Int) old_js (0 : Int))))

noncomputable def solver_which_implies_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (ci_values : (List (Option Int))) (cj_values : (List (Option Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_values)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_values)
|--
  ((( &( "ci" ) )) # Int |->_)
  ** ((( &( "cj" ) )) # Int |->_)
) ∨
(
forall (ci_values : (List (Option Int))) (cj_values : (List (Option Int))) ,
  (intArray.mixed_full ( &( "ci" ) ) 1 ci_values)
  ** (intArray.mixed_full ( &( "cj" ) ) 1 cj_values)
|--
  EX x : Int, EX x_2 : Int,
  ((( &( "cj" ) )) # Int |-> (x_2))
  ** ((( &( "ci" ) )) # Int |-> (x))
)

noncomputable def solver_which_implies_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (bi : Int) (bj : Int) (bi_values : (List Int)) (bj_values : (List Int)) ,
  (intArray.full bi 1 bi_values)
  ** (intArray.full bj 1 bj_values)
|--
  EX bi_cells : (List (Option Int)), EX bj_cells : (List (Option Int)),
  “ (((@Zlength (Option Int)) (bi_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (bj_cells)) = 1) ”
  &&  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
) ∨
(
forall (bi : Int) (bj : Int) (bi_values : (List Int)) (bj_values : (List Int)) ,
  (intArray.full bi 1 bi_values)
  ** (intArray.full bj 1 bj_values)
|--
  EX bi_cells : (List (Option Int)), EX bj_cells : (List (Option Int)),
  “ (((@Zlength (Option Int)) (bi_cells)) = 1) ” &&
  “ (((@Zlength (Option Int)) (bj_cells)) = 1) ”
  &&  (intArray.mixed_full bi 1 bi_cells)
  ** (intArray.mixed_full bj 1 bj_cells)
)


structure VC_Correct [programVariables : CEnv] : Type where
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
  proof_of_feasible_safety_wit_16 : feasible_safety_wit_16 (programVariables := programVariables)
  proof_of_feasible_safety_wit_17 : feasible_safety_wit_17 (programVariables := programVariables)
  proof_of_feasible_safety_wit_18 : feasible_safety_wit_18 (programVariables := programVariables)
  proof_of_feasible_safety_wit_19 : feasible_safety_wit_19 (programVariables := programVariables)
  proof_of_feasible_safety_wit_20 : feasible_safety_wit_20 (programVariables := programVariables)
  proof_of_feasible_safety_wit_21 : feasible_safety_wit_21 (programVariables := programVariables)
  proof_of_feasible_safety_wit_22 : feasible_safety_wit_22 (programVariables := programVariables)
  proof_of_feasible_safety_wit_23 : feasible_safety_wit_23 (programVariables := programVariables)
  proof_of_feasible_safety_wit_24 : feasible_safety_wit_24 (programVariables := programVariables)
  proof_of_feasible_safety_wit_25 : feasible_safety_wit_25 (programVariables := programVariables)
  proof_of_feasible_safety_wit_26 : feasible_safety_wit_26 (programVariables := programVariables)
  proof_of_feasible_safety_wit_27 : feasible_safety_wit_27 (programVariables := programVariables)
  proof_of_feasible_safety_wit_28 : feasible_safety_wit_28 (programVariables := programVariables)
  proof_of_feasible_safety_wit_29 : feasible_safety_wit_29 (programVariables := programVariables)
  proof_of_feasible_safety_wit_30 : feasible_safety_wit_30 (programVariables := programVariables)
  proof_of_feasible_safety_wit_31 : feasible_safety_wit_31 (programVariables := programVariables)
  proof_of_feasible_safety_wit_32 : feasible_safety_wit_32 (programVariables := programVariables)
  proof_of_feasible_safety_wit_33 : feasible_safety_wit_33 (programVariables := programVariables)
  proof_of_feasible_safety_wit_34 : feasible_safety_wit_34 (programVariables := programVariables)
  proof_of_feasible_safety_wit_35 : feasible_safety_wit_35 (programVariables := programVariables)
  proof_of_feasible_safety_wit_36 : feasible_safety_wit_36 (programVariables := programVariables)
  proof_of_feasible_safety_wit_37 : feasible_safety_wit_37 (programVariables := programVariables)
  proof_of_feasible_safety_wit_38 : feasible_safety_wit_38 (programVariables := programVariables)
  proof_of_feasible_safety_wit_39 : feasible_safety_wit_39 (programVariables := programVariables)
  proof_of_feasible_safety_wit_40 : feasible_safety_wit_40 (programVariables := programVariables)
  proof_of_feasible_safety_wit_41 : feasible_safety_wit_41 (programVariables := programVariables)
  proof_of_feasible_safety_wit_42 : feasible_safety_wit_42 (programVariables := programVariables)
  proof_of_feasible_safety_wit_43 : feasible_safety_wit_43 (programVariables := programVariables)
  proof_of_feasible_entail_wit_8 : feasible_entail_wit_8 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_8 : feasible_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_feasible_partial_solve_wit_9 : feasible_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_safety_wit_13 : solver_safety_wit_13 (programVariables := programVariables)
  proof_of_solver_safety_wit_14 : solver_safety_wit_14 (programVariables := programVariables)
  proof_of_solver_safety_wit_15 : solver_safety_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_feasible_safety_wit_1 : feasible_safety_wit_1 (programVariables := programVariables)
  proof_of_feasible_safety_wit_2 : feasible_safety_wit_2 (programVariables := programVariables)
  proof_of_feasible_safety_wit_15 : feasible_safety_wit_15 (programVariables := programVariables)
  proof_of_feasible_entail_wit_1 : feasible_entail_wit_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_2 : feasible_entail_wit_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_3 : feasible_entail_wit_3 (programVariables := programVariables)
  proof_of_feasible_entail_wit_4 : feasible_entail_wit_4 (programVariables := programVariables)
  proof_of_feasible_entail_wit_5_1 : feasible_entail_wit_5_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_5_2 : feasible_entail_wit_5_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_6_1 : feasible_entail_wit_6_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_6_2 : feasible_entail_wit_6_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_7 : feasible_entail_wit_7 (programVariables := programVariables)
  proof_of_feasible_entail_wit_9_1 : feasible_entail_wit_9_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_9_2 : feasible_entail_wit_9_2 (programVariables := programVariables)
  proof_of_feasible_entail_wit_10_1 : feasible_entail_wit_10_1 (programVariables := programVariables)
  proof_of_feasible_entail_wit_10_2 : feasible_entail_wit_10_2 (programVariables := programVariables)
  proof_of_feasible_return_wit_1 : feasible_return_wit_1 (programVariables := programVariables)
  proof_of_feasible_return_wit_2 : feasible_return_wit_2 (programVariables := programVariables)
  proof_of_feasible_which_implies_wit_1 : feasible_which_implies_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_12 : solver_safety_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure (programVariables := programVariables)
  proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_3 : solver_which_implies_wit_3 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_4 : solver_which_implies_wit_4 (programVariables := programVariables)
  proof_of_solver_which_implies_wit_5 : solver_which_implies_wit_5 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_goal
