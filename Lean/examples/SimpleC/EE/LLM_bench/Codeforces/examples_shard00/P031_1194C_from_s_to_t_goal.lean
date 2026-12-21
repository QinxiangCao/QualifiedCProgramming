import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib
import SimpleC.stdlib.string_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.string_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.stddef_h_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P031_1194C_from_s_to_t_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH26 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (NoSubsequence source target)) (PreH4 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH5 : (NonnegativeCounts counts)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (i = ((@Zlength Int) (source)))) (PreH11 : (IsSubsequence source target)) (PreH12 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH13 : (NonnegativeCounts counts)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i < ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH15 : (97 <= (Znth i source (0 : Int)))) (PreH16 : ((Znth i source (0 : Int)) <= 122)) (PreH17 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((INT_MIN) <= ((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i < ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH15 : (97 <= (Znth i pool (0 : Int)))) (PreH16 : ((Znth i pool (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”
)

noncomputable def solver_safety_wit_36_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_36_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((INT_MIN) <= ((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) ”

noncomputable def solver_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i < ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH15 : (97 <= (Znth i target (0 : Int)))) (PreH16 : ((Znth i target (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ False ”

noncomputable def solver_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) ”
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) ”
)

noncomputable def solver_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1) <= INT_MAX) ”

noncomputable def solver_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((INT_MIN) <= ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) ”

noncomputable def solver_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) ”

noncomputable def solver_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 97) ”

noncomputable def solver_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (IsSubsequence source target)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (target)))) (PreH4 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts)) (PreH5 : (SupplyShortage source pool target)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) >= (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) >= (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i = ((@Zlength Int) (target)))) (PreH2 : (IsSubsequence source target)) (PreH3 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) ((@Zlength Int) (target)) counts)) (PreH4 : (NonnegativeCounts counts)) (PreH5 : (CanInsertFromPool source pool target)) ,
  ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "t" ) )) # Ptr |-> (t))
  ** ((( &( "p" ) )) # Ptr |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@repeat_Z Int) ((0 : Int)) (26)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  EX counts : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (source))) ” &&
  “ ((0 : Int) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int))) ” &&
  “ (97 <= (Znth (0 : Int) target (0 : Int))) ” &&
  “ ((Znth (0 : Int) target (0 : Int)) <= 122) ” &&
  “ ((0 : Int) < ((@Zlength Int) (source))) ” &&
  “ ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int))) ” &&
  “ (97 <= (Znth (0 : Int) source (0 : Int))) ” &&
  “ ((Znth (0 : Int) source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target (0 : Int) (0 : Int)) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  TT && emp 
|--
  “ (NonnegativeCounts ((@repeat_Z Int) ((0 : Int)) (26))) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26))) ” &&
  “ (GreedyPrefixMatch source target (0 : Int) (0 : Int)) ” &&
  “ ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int))) ” &&
  “ ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  (NonnegativeCounts ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  (CountState source pool target (0 : Int) (0 : Int) (0 : Int) ((@repeat_Z Int) ((0 : Int)) (26)))

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  (GreedyPrefixMatch source target (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int)))

noncomputable def solver_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (source)))) -> ((97 <= (Znth idx source (0 : Int))) ∧ ((Znth idx source (0 : Int)) <= 122)))) (PreH8 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (target)))) -> ((97 <= (Znth idx target (0 : Int))) ∧ ((Znth idx target (0 : Int)) <= 122)))) (PreH9 : forall (idx : Int), ((((0 : Int) <= idx) ∧ (idx < ((@Zlength Int) (pool)))) -> ((97 <= (Znth idx pool (0 : Int))) ∧ ((Znth idx pool (0 : Int)) <= 122)))) ,
  ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int)))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_3 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_3) ” &&
  “ (NonnegativeCounts counts_3) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_3))

noncomputable def solver_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_3 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_3) ” &&
  “ (NonnegativeCounts counts_3) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_3))

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_3 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_3) ” &&
  “ (NonnegativeCounts counts_3) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_3))

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_3 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_3) ” &&
  “ (NonnegativeCounts counts_3) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_3))

noncomputable def solver_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_3_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH26 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH26 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH26 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) = ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) < ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 1) source (0 : Int))) ” &&
  “ (97 <= (Znth (i + 1) source (0 : Int))) ” &&
  “ ((Znth (i + 1) source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target (j + 1) (i + 1)) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) = ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((i + 1) = ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target (j + 1) (i + 1)) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (j + 1) target (0 : Int))) ” &&
  “ (97 <= (Znth (j + 1) target (0 : Int))) ” &&
  “ ((Znth (j + 1) target (0 : Int)) <= 122) ” &&
  “ ((i + 1) < ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 1) source (0 : Int))) ” &&
  “ (97 <= (Znth (i + 1) source (0 : Int))) ” &&
  “ ((Znth (i + 1) source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target (j + 1) (i + 1)) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (j + 1) target (0 : Int))) ” &&
  “ (97 <= (Znth (j + 1) target (0 : Int))) ” &&
  “ ((Znth (j + 1) target (0 : Int)) <= 122) ” &&
  “ ((i + 1) = ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target (j + 1) (i + 1)) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (source)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= ((@Zlength Int) (target)))) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (source)))) (PreH17 : (j < ((@Zlength Int) (target)))) (PreH18 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH19 : (97 <= (Znth j target (0 : Int)))) (PreH20 : ((Znth j target (0 : Int)) <= 122)) (PreH21 : (i < ((@Zlength Int) (source)))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH23 : (97 <= (Znth i source (0 : Int)))) (PreH24 : ((Znth i source (0 : Int)) <= 122)) (PreH25 : (GreedyPrefixMatch source target j i)) (PreH26 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH27 : (NonnegativeCounts counts)) (PreH28 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH29 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) = ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target (j + 1) i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (j + 1) target (0 : Int))) ” &&
  “ (97 <= (Znth (j + 1) target (0 : Int))) ” &&
  “ ((Znth (j + 1) target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target (j + 1) i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_7_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) = ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target (j + 1) i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ ((j + 1) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (j + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (j + 1) target (0 : Int))) ” &&
  “ (97 <= (Znth (j + 1) target (0 : Int))) ” &&
  “ ((Znth (j + 1) target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target (j + 1) i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int), EX j_2 : Int,
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j_2 = ((@Zlength Int) (target))) ” &&
  “ ((Znth j_2 (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j_2 i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j_2 (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int), EX j_2 : Int,
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j_2) ” &&
  “ (j_2 <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j_2 = ((@Zlength Int) (target))) ” &&
  “ ((Znth j_2 (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j_2 i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth j_2 (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ (NoSubsequence source target) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (NoSubsequence source target) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH24 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (NoSubsequence source target)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ (IsSubsequence source target) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (IsSubsequence source target) ”
  &&  emp
)

noncomputable def solver_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (IsSubsequence source target)

noncomputable def solver_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (i = ((@Zlength Int) (source)))) (PreH11 : (IsSubsequence source target)) (PreH12 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH13 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (source))) ” &&
  “ ((0 : Int) < ((@Zlength Int) (source))) ” &&
  “ ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int))) ” &&
  “ (97 <= (Znth (0 : Int) source (0 : Int))) ” &&
  “ ((Znth (0 : Int) source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (i = ((@Zlength Int) (source)))) (PreH11 : (IsSubsequence source target)) (PreH12 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH13 : (NonnegativeCounts counts)) ,
  TT && emp 
|--
  “ ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (i = ((@Zlength Int) (source)))) (PreH11 : (IsSubsequence source target)) (PreH12 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH13 : (NonnegativeCounts counts)) ,
  ((Znth (0 : Int) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) source (0 : Int)))

noncomputable def solver_entail_wit_13_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_13_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i < ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH15 : (97 <= (Znth i source (0 : Int)))) (PreH16 : ((Znth i source (0 : Int)) <= 122)) (PreH17 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_14_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_14_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i < ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH15 : (97 <= (Znth i source (0 : Int)))) (PreH16 : ((Znth i source (0 : Int)) <= 122)) (PreH17 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i < ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH15 : (97 <= (Znth i source (0 : Int)))) (PreH16 : ((Znth i source (0 : Int)) <= 122)) (PreH17 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((i + 1) = ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target (i + 1) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (source))) ” &&
  “ ((i + 1) < ((@Zlength Int) (source))) ” &&
  “ ((Znth (i + 1) (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 1) source (0 : Int))) ” &&
  “ (97 <= (Znth (i + 1) source (0 : Int))) ” &&
  “ ((Znth (i + 1) source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target (i + 1) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (pool))) ” &&
  “ ((0 : Int) < ((@Zlength Int) (pool))) ” &&
  “ ((Znth (0 : Int) (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) pool (0 : Int))) ” &&
  “ (97 <= (Znth (0 : Int) pool (0 : Int))) ” &&
  “ ((Znth (0 : Int) pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) (0 : Int) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (0 : Int) (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) pool (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  ((Znth (0 : Int) (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) pool (0 : Int)))

noncomputable def solver_entail_wit_18_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i = ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_18_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i < ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH15 : (97 <= (Znth i pool (0 : Int)))) (PreH16 : ((Znth i pool (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i = ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_19_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_19_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i < ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH15 : (97 <= (Znth i pool (0 : Int)))) (PreH16 : ((Znth i pool (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i < ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH15 : (97 <= (Znth i pool (0 : Int)))) (PreH16 : ((Znth i pool (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) + 1)) (counts)))
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (pool))) ” &&
  “ ((i + 1) = ((@Zlength Int) (pool))) ” &&
  “ ((Znth (i + 1) (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) (i + 1) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (pool))) ” &&
  “ ((i + 1) < ((@Zlength Int) (pool))) ” &&
  “ ((Znth (i + 1) (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 1) pool (0 : Int))) ” &&
  “ (97 <= (Znth (i + 1) pool (0 : Int))) ” &&
  “ ((Znth (i + 1) pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) (i + 1) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int))) ” &&
  “ (97 <= (Znth (0 : Int) target (0 : Int))) ” &&
  “ ((Znth (0 : Int) target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (0 : Int) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int))) ”
  &&  emp
)

noncomputable def solver_entail_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  ((Znth (0 : Int) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (0 : Int) target (0 : Int)))

noncomputable def solver_entail_wit_23_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i = ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_23_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i < ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH15 : (97 <= (Znth i target (0 : Int)))) (PreH16 : ((Znth i target (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i = ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_24_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)

noncomputable def solver_entail_wit_24_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i < ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH15 : (97 <= (Znth i target (0 : Int)))) (PreH16 : ((Znth i target (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i < ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH15 : (97 <= (Znth i target (0 : Int)))) (PreH16 : ((Znth i target (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH18 : (NonnegativeCounts counts)) (PreH19 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_entail_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) < (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  EX counts_2 : (List Int),
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts_2) ” &&
  “ (SupplyShortage source pool target) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) < (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (SupplyShortage source pool target) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts))) ”
  &&  emp
)

noncomputable def solver_entail_wit_26_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) < (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (SupplyShortage source pool target)

noncomputable def solver_entail_wit_26_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) < (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))

noncomputable def solver_entail_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int)) >= (0 : Int))) (PreH2 : (97 <= (Znth i target (0 : Int)))) (PreH3 : ((Znth i target (0 : Int)) <= 122)) (PreH4 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH5 : (1 <= ((@Zlength Int) (source)))) (PreH6 : (((@Zlength Int) (source)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (target)))) (PreH8 : (((@Zlength Int) (target)) <= 100)) (PreH9 : (1 <= ((@Zlength Int) (pool)))) (PreH10 : (((@Zlength Int) (pool)) <= 100)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH14 : (IsSubsequence source target)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i <= ((@Zlength Int) (target)))) (PreH17 : (i < ((@Zlength Int) (target)))) (PreH18 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH19 : (97 <= (Znth i target (0 : Int)))) (PreH20 : ((Znth i target (0 : Int)) <= 122)) (PreH21 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((i + 1) = ((@Zlength Int) (target))) ” &&
  “ ((Znth (i + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))
  ||
  (EX counts_2 : (List Int),
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (target))) ” &&
  “ ((i + 1) < ((@Zlength Int) (target))) ” &&
  “ ((Znth (i + 1) (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth (i + 1) target (0 : Int))) ” &&
  “ (97 <= (Znth (i + 1) target (0 : Int))) ” &&
  “ ((Znth (i + 1) target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2))

noncomputable def solver_entail_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  EX counts_2 : (List Int),
  “ (i = ((@Zlength Int) (target))) ” &&
  “ (IsSubsequence source target) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) ((@Zlength Int) (target)) counts_2) ” &&
  “ (NonnegativeCounts counts_2) ” &&
  “ (CanInsertFromPool source pool target) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts_2)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  TT && emp 
|--
  “ (CanInsertFromPool source pool target) ”
  &&  emp
)

noncomputable def solver_entail_wit_28_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (CanInsertFromPool source pool target)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i = ((@Zlength Int) (target)))) (PreH2 : (IsSubsequence source target)) (PreH3 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) ((@Zlength Int) (target)) counts)) (PreH4 : (NonnegativeCounts counts)) (PreH5 : (CanInsertFromPool source pool target)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool 1) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i = ((@Zlength Int) (target)))) (PreH2 : (IsSubsequence source target)) (PreH3 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) ((@Zlength Int) (target)) counts)) (PreH4 : (NonnegativeCounts counts)) (PreH5 : (CanInsertFromPool source pool target)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool 1) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (i = ((@Zlength Int) (target)))) (PreH2 : (IsSubsequence source target)) (PreH3 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) ((@Zlength Int) (target)) counts)) (PreH4 : (NonnegativeCounts counts)) (PreH5 : (CanInsertFromPool source pool target)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool 1)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (IsSubsequence source target)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (target)))) (PreH4 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts)) (PreH5 : (SupplyShortage source pool target)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (IsSubsequence source target)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (target)))) (PreH4 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts)) (PreH5 : (SupplyShortage source pool target)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (IsSubsequence source target)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i < ((@Zlength Int) (target)))) (PreH4 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) (i + 1) counts)) (PreH5 : (SupplyShortage source pool target)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int))

noncomputable def solver_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (NoSubsequence source target)) (PreH4 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH5 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int)) ”
  &&  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
) ∨
(
forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (NoSubsequence source target)) (PreH4 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH5 : (NonnegativeCounts counts)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int)) ”
  &&  emp
)

noncomputable def solver_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (counts : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (NoSubsequence source target)) (PreH4 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH5 : (NonnegativeCounts counts)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_lib.Spec  source target pool (0 : Int))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i < ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH20 : (97 <= (Znth i source (0 : Int)))) (PreH21 : ((Znth i source (0 : Int)) <= 122)) (PreH22 : (GreedyPrefixMatch source target j i)) (PreH23 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH24 : (NonnegativeCounts counts)) (PreH25 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j < ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH16 : (97 <= (Znth j target (0 : Int)))) (PreH17 : ((Znth j target (0 : Int)) <= 122)) (PreH18 : (i = ((@Zlength Int) (source)))) (PreH19 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (target)))) (PreH6 : (((@Zlength Int) (target)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (pool)))) (PreH8 : (((@Zlength Int) (pool)) <= 100)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= ((@Zlength Int) (target)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (j < ((@Zlength Int) (target)))) (PreH17 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH18 : (97 <= (Znth j target (0 : Int)))) (PreH19 : ((Znth j target (0 : Int)) <= 122)) (PreH20 : (i < ((@Zlength Int) (source)))) (PreH21 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH22 : (97 <= (Znth i source (0 : Int)))) (PreH23 : ((Znth i source (0 : Int)) <= 122)) (PreH24 : (GreedyPrefixMatch source target j i)) (PreH25 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH26 : (NonnegativeCounts counts)) (PreH27 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH28 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < ((@Zlength Int) (source)))) (PreH3 : (1 <= ((@Zlength Int) (source)))) (PreH4 : (((@Zlength Int) (source)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (target)))) (PreH6 : (((@Zlength Int) (target)) <= 100)) (PreH7 : (1 <= ((@Zlength Int) (pool)))) (PreH8 : (((@Zlength Int) (pool)) <= 100)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : (j <= ((@Zlength Int) (target)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (j < ((@Zlength Int) (target)))) (PreH17 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int)))) (PreH18 : (97 <= (Znth j target (0 : Int)))) (PreH19 : ((Znth j target (0 : Int)) <= 122)) (PreH20 : (i < ((@Zlength Int) (source)))) (PreH21 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH22 : (97 <= (Znth i source (0 : Int)))) (PreH23 : ((Znth i source (0 : Int)) <= 122)) (PreH24 : (GreedyPrefixMatch source target j i)) (PreH25 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH26 : (NonnegativeCounts counts)) (PreH27 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) (PreH28 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j < ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth j target (0 : Int))) ” &&
  “ (97 <= (Znth j target (0 : Int))) ” &&
  “ ((Znth j target (0 : Int)) <= 122) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((t + (j * sizeof(CHAR)))) # Char |-> ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t j (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (GreedyPrefixMatch source target j i)) (PreH21 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH22 : (NonnegativeCounts counts)) (PreH23 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (j : Int) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : (j <= ((@Zlength Int) (target)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= ((@Zlength Int) (source)))) (PreH14 : (j = ((@Zlength Int) (target)))) (PreH15 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH16 : (i = ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH18 : (GreedyPrefixMatch source target j i)) (PreH19 : (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts)) (PreH20 : (NonnegativeCounts counts)) (PreH21 : ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= ((@Zlength Int) (target))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (j = ((@Zlength Int) (target))) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (GreedyPrefixMatch source target j i) ” &&
  “ (CountState source pool target (0 : Int) (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth j (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i = ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i = ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (source)))) (PreH13 : (i < ((@Zlength Int) (source)))) (PreH14 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH15 : (97 <= (Znth i source (0 : Int)))) (PreH16 : ((Znth i source (0 : Int)) <= 122)) (PreH17 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((s + (i * sizeof(CHAR)))) # Char |-> ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i s i (0 : Int) (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i source (0 : Int)))) (PreH2 : ((Znth i source (0 : Int)) <= 122)) (PreH3 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (source)))) (PreH16 : (i < ((@Zlength Int) (source)))) (PreH17 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int)))) (PreH18 : (97 <= (Znth i source (0 : Int)))) (PreH19 : ((Znth i source (0 : Int)) <= 122)) (PreH20 : (CountState source pool target i (0 : Int) (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (source))) ” &&
  “ (i < ((@Zlength Int) (source))) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i source (0 : Int))) ” &&
  “ (97 <= (Znth i source (0 : Int))) ” &&
  “ ((Znth i source (0 : Int)) <= 122) ” &&
  “ (CountState source pool target i (0 : Int) (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (source ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i = ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH16 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i = ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char |-> ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i p i (0 : Int) (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (pool)))) (PreH13 : (i < ((@Zlength Int) (pool)))) (PreH14 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH15 : (97 <= (Znth i pool (0 : Int)))) (PreH16 : ((Znth i pool (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH18 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char |-> ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i p i (0 : Int) (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((p + (i * sizeof(CHAR)))) # Char |-> ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i p i (0 : Int) (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i pool (0 : Int)))) (PreH2 : ((Znth i pool (0 : Int)) <= 122)) (PreH3 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (pool)))) (PreH16 : (i < ((@Zlength Int) (pool)))) (PreH17 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int)))) (PreH18 : (97 <= (Znth i pool (0 : Int)))) (PreH19 : ((Znth i pool (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (pool))) ” &&
  “ (i < ((@Zlength Int) (pool))) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i pool (0 : Int))) ” &&
  “ (97 <= (Znth i pool (0 : Int))) ” &&
  “ ((Znth i pool (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) i (0 : Int) counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (pool ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i = ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int))) (PreH15 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH16 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i = ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (0 : Int)) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (source)))) (PreH2 : (((@Zlength Int) (source)) <= 100)) (PreH3 : (1 <= ((@Zlength Int) (target)))) (PreH4 : (((@Zlength Int) (target)) <= 100)) (PreH5 : (1 <= ((@Zlength Int) (pool)))) (PreH6 : (((@Zlength Int) (pool)) <= 100)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH10 : (IsSubsequence source target)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= ((@Zlength Int) (target)))) (PreH13 : (i < ((@Zlength Int) (target)))) (PreH14 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH15 : (97 <= (Znth i target (0 : Int)))) (PreH16 : ((Znth i target (0 : Int)) <= 122)) (PreH17 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH18 : (NonnegativeCounts counts)) ,
  (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)

noncomputable def solver_partial_solve_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
  ** (intArray.full ( &( "cnt" ) ) 26 counts)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 counts)
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((t + (i * sizeof(CHAR)))) # Char |-> ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i t i (0 : Int) (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)

noncomputable def solver_partial_solve_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (source : (List Int)) (target : (List Int)) (pool : (List Int)) (s : Int) (t : Int) (p : Int) (counts : (List Int)) (i : Int) ,
forall (PreH1 : (97 <= (Znth i target (0 : Int)))) (PreH2 : ((Znth i target (0 : Int)) <= 122)) (PreH3 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH4 : (1 <= ((@Zlength Int) (source)))) (PreH5 : (((@Zlength Int) (source)) <= 100)) (PreH6 : (1 <= ((@Zlength Int) (target)))) (PreH7 : (((@Zlength Int) (target)) <= 100)) (PreH8 : (1 <= ((@Zlength Int) (pool)))) (PreH9 : (((@Zlength Int) (pool)) <= 100)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122)))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122)))) (PreH13 : (IsSubsequence source target)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= ((@Zlength Int) (target)))) (PreH16 : (i < ((@Zlength Int) (target)))) (PreH17 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int)))) (PreH18 : (97 <= (Znth i target (0 : Int)))) (PreH19 : ((Znth i target (0 : Int)) <= 122)) (PreH20 : (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts)) (PreH21 : (NonnegativeCounts counts)) (PreH22 : ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int))) ,
  (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.full ( &( "cnt" ) ) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)
|--
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (1 <= ((@Zlength Int) (source))) ” &&
  “ (((@Zlength Int) (source)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (target))) ” &&
  “ (((@Zlength Int) (target)) <= 100) ” &&
  “ (1 <= ((@Zlength Int) (pool))) ” &&
  “ (((@Zlength Int) (pool)) <= 100) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (source)))) -> ((97 <= (Znth k source (0 : Int))) ∧ ((Znth k source (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (target)))) -> ((97 <= (Znth k target (0 : Int))) ∧ ((Znth k target (0 : Int)) <= 122))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (pool)))) -> ((97 <= (Znth k pool (0 : Int))) ∧ ((Znth k pool (0 : Int)) <= 122))) ” &&
  “ (IsSubsequence source target) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (target))) ” &&
  “ (i < ((@Zlength Int) (target))) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) = (Znth i target (0 : Int))) ” &&
  “ (97 <= (Znth i target (0 : Int))) ” &&
  “ ((Znth i target (0 : Int)) <= 122) ” &&
  “ (CountState source pool target ((@Zlength Int) (source)) ((@Zlength Int) (pool)) i counts) ” &&
  “ (NonnegativeCounts counts) ” &&
  “ ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) ≠ (0 : Int)) ”
  &&  (((( &( "cnt" ) ) + (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) * sizeof(INT)))) # Int |-> ((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)) (0 : Int))))
  ** (intArray.missing_i ( &( "cnt" ) ) ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) (0 : Int) 26 ((@replace_Znth Int) (((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97)) (((Znth ((Znth i (target ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) - 97) counts (0 : Int)) - 1)) (counts)))
  ** (charArray.full t (((@Zlength Int) (target)) + 1) (target ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.full s (((@Zlength Int) (source)) + 1) (source ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg s (((@Zlength Int) (source)) + 1) 105)
  ** (charArray.undef_seg t (((@Zlength Int) (target)) + 1) 105)
  ** (charArray.full p (((@Zlength Int) (pool)) + 1) (pool ++ ((0 : Int) :: (@List.nil Int))))
  ** (charArray.undef_seg p (((@Zlength Int) (pool)) + 1) 105)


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
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_safety_wit_32 : solver_safety_wit_32 (programVariables := programVariables)
  proof_of_solver_safety_wit_33 : solver_safety_wit_33 (programVariables := programVariables)
  proof_of_solver_safety_wit_34 : solver_safety_wit_34 (programVariables := programVariables)
  proof_of_solver_safety_wit_35 : solver_safety_wit_35 (programVariables := programVariables)
  proof_of_solver_safety_wit_37 : solver_safety_wit_37 (programVariables := programVariables)
  proof_of_solver_safety_wit_38 : solver_safety_wit_38 (programVariables := programVariables)
  proof_of_solver_safety_wit_39 : solver_safety_wit_39 (programVariables := programVariables)
  proof_of_solver_safety_wit_40 : solver_safety_wit_40 (programVariables := programVariables)
  proof_of_solver_safety_wit_41 : solver_safety_wit_41 (programVariables := programVariables)
  proof_of_solver_safety_wit_42 : solver_safety_wit_42 (programVariables := programVariables)
  proof_of_solver_safety_wit_44 : solver_safety_wit_44 (programVariables := programVariables)
  proof_of_solver_safety_wit_45 : solver_safety_wit_45 (programVariables := programVariables)
  proof_of_solver_safety_wit_46 : solver_safety_wit_46 (programVariables := programVariables)
  proof_of_solver_safety_wit_47 : solver_safety_wit_47 (programVariables := programVariables)
  proof_of_solver_safety_wit_48 : solver_safety_wit_48 (programVariables := programVariables)
  proof_of_solver_safety_wit_49 : solver_safety_wit_49 (programVariables := programVariables)
  proof_of_solver_safety_wit_50 : solver_safety_wit_50 (programVariables := programVariables)
  proof_of_solver_safety_wit_51 : solver_safety_wit_51 (programVariables := programVariables)
  proof_of_solver_safety_wit_52 : solver_safety_wit_52 (programVariables := programVariables)
  proof_of_solver_safety_wit_53 : solver_safety_wit_53 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_15 : solver_entail_wit_15 (programVariables := programVariables)
  proof_of_solver_entail_wit_18_1 : solver_entail_wit_18_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_18_2 : solver_entail_wit_18_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_1 : solver_entail_wit_19_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_19_2 : solver_entail_wit_19_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_20 : solver_entail_wit_20 (programVariables := programVariables)
  proof_of_solver_entail_wit_23_1 : solver_entail_wit_23_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_23_2 : solver_entail_wit_23_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_24_1 : solver_entail_wit_24_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_24_2 : solver_entail_wit_24_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_25 : solver_entail_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_36 : solver_safety_wit_36 (programVariables := programVariables)
  proof_of_solver_safety_wit_43 : solver_safety_wit_43 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_12 : solver_entail_wit_12 (programVariables := programVariables)
  proof_of_solver_entail_wit_16 : solver_entail_wit_16 (programVariables := programVariables)
  proof_of_solver_entail_wit_17 : solver_entail_wit_17 (programVariables := programVariables)
  proof_of_solver_entail_wit_21 : solver_entail_wit_21 (programVariables := programVariables)
  proof_of_solver_entail_wit_22 : solver_entail_wit_22 (programVariables := programVariables)
  proof_of_solver_entail_wit_26 : solver_entail_wit_26 (programVariables := programVariables)
  proof_of_solver_entail_wit_27 : solver_entail_wit_27 (programVariables := programVariables)
  proof_of_solver_entail_wit_28 : solver_entail_wit_28 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)
  proof_of_solver_return_wit_3 : solver_return_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P031_1194C_from_s_to_t_goal
