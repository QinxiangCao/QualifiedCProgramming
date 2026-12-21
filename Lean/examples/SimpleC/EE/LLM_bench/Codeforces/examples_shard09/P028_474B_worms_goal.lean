import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P028_474B_worms_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def locate_pile_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n «prefix» (0 : Int)))) (PreH8 : (PrefixSums pile_sizes «prefix»)) ,
  ((( &( "lo" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def locate_pile_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
) ∨
(
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”
)

noncomputable def locate_pile_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX) ”

noncomputable def locate_pile_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((INT_MIN) <= (lo + (Z.quot (hi - lo) 2))) ”

noncomputable def locate_pile_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (((hi - lo) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def locate_pile_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((hi - lo) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - lo)) ”

noncomputable def locate_pile_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def locate_pile_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
|--
  “ (((lo + (Z.quot (hi - lo) 2)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((lo + (Z.quot (hi - lo) 2)) + 1)) ”

noncomputable def locate_pile_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def locate_pile_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n «prefix» (0 : Int)))) (PreH8 : (PrefixSums pile_sizes «prefix»)) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (n <= n) ” &&
  “ ((Znth (1 - 1) «prefix» (0 : Int)) < q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ”
  &&  (int64Array.full pre (n + 1) «prefix»)
) ∨
(
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n «prefix» (0 : Int)))) (PreH8 : (PrefixSums pile_sizes «prefix»)) ,
  TT && emp 
|--
  “ ((Znth (1 - 1) «prefix» (0 : Int)) < q) ”
  &&  emp
)

noncomputable def locate_pile_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Int) (pile_sizes)))) (PreH4 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : (1 <= q)) (PreH7 : (q <= (Znth n «prefix» (0 : Int)))) (PreH8 : (PrefixSums pile_sizes «prefix»)) ,
  ((Znth (1 - 1) «prefix» (0 : Int)) < q)

noncomputable def locate_pile_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo < hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) < hi) ” &&
  “ (q <= 9223372036854775807) ” &&
  “ (q >= (-9223372036854775808)) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ ((Znth (lo - 1) «prefix» (0 : Int)) < q) ” &&
  “ (q <= (Znth hi «prefix» (0 : Int))) ”
  &&  ((( &( "lo" ) )) # Int |-> (lo))
  ** ((( &( "mid" ) )) # Int |-> ((lo + (Z.quot (hi - lo) 2))))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "q" ) )) # Int64 |-> (q))
  ** (int64Array.full pre (n + 1) «prefix»)
) ∨
(
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (q <= 9223372036854775807)) (PreH2 : (q >= (-9223372036854775808))) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot (hi - lo) 2)) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH17 : (PrefixSums pile_sizes «prefix»)) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n «prefix» (0 : Int)))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH24 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  TT && emp 
|--
  “ ((lo + (Z.quot (hi - lo) 2)) < hi) ” &&
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ”
  &&  emp
)

noncomputable def locate_pile_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (q <= 9223372036854775807)) (PreH2 : (q >= (-9223372036854775808))) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot (hi - lo) 2)) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH17 : (PrefixSums pile_sizes «prefix»)) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n «prefix» (0 : Int)))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH24 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((lo + (Z.quot (hi - lo) 2)) < hi)

noncomputable def locate_pile_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (q <= 9223372036854775807)) (PreH2 : (q >= (-9223372036854775808))) (PreH3 : (hi <= INT_MAX)) (PreH4 : (lo <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : ((lo + (Z.quot (hi - lo) 2)) <= INT_MAX)) (PreH7 : (hi >= INT_MIN)) (PreH8 : (lo >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (Z.quot (hi - lo) 2)) >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH17 : (PrefixSums pile_sizes «prefix»)) (PreH18 : (1 <= q)) (PreH19 : (q <= (Znth n «prefix» (0 : Int)))) (PreH20 : (1 <= lo)) (PreH21 : (lo <= hi)) (PreH22 : (hi <= n)) (PreH23 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH24 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (lo <= (lo + (Z.quot (hi - lo) 2)))

noncomputable def locate_pile_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) >= q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) <= n) ” &&
  “ ((Znth (lo - 1) «prefix» (0 : Int)) < q) ” &&
  “ (q <= (Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int))) ”
  &&  (int64Array.full pre (n + 1) «prefix»)

noncomputable def locate_pile_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ” &&
  “ (1 <= ((lo + (Z.quot (hi - lo) 2)) + 1)) ” &&
  “ (((lo + (Z.quot (hi - lo) 2)) + 1) <= hi) ” &&
  “ (hi <= n) ” &&
  “ ((Znth (((lo + (Z.quot (hi - lo) 2)) + 1) - 1) «prefix» (0 : Int)) < q) ” &&
  “ (q <= (Znth hi «prefix» (0 : Int))) ”
  &&  (int64Array.full pre (n + 1) «prefix»)
) ∨
(
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  TT && emp 
|--
  “ ((Znth (((lo + (Z.quot (hi - lo) 2)) + 1) - 1) «prefix» (0 : Int)) < q) ”
  &&  emp
)

noncomputable def locate_pile_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int)) < q)) (PreH2 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH3 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH4 : (q <= 9223372036854775807)) (PreH5 : (q >= (-9223372036854775808))) (PreH6 : (n <= INT_MAX)) (PreH7 : (n >= INT_MIN)) (PreH8 : (lo < hi)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100000)) (PreH11 : (n = ((@Zlength Int) (pile_sizes)))) (PreH12 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH14 : (PrefixSums pile_sizes «prefix»)) (PreH15 : (1 <= q)) (PreH16 : (q <= (Znth n «prefix» (0 : Int)))) (PreH17 : (1 <= lo)) (PreH18 : (lo <= hi)) (PreH19 : (hi <= n)) (PreH20 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH21 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  ((Znth (((lo + (Z.quot (hi - lo) 2)) + 1) - 1) «prefix» (0 : Int)) < q)

noncomputable def locate_pile_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ (PileIndex pile_sizes q lo) ”
  &&  (int64Array.full pre (n + 1) «prefix»)
) ∨
(
forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  TT && emp 
|--
  “ (PileIndex pile_sizes q lo) ”
  &&  emp
)

noncomputable def locate_pile_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo >= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Int) (pile_sizes)))) (PreH5 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : (PrefixSums pile_sizes «prefix»)) (PreH8 : (1 <= q)) (PreH9 : (q <= (Znth n «prefix» (0 : Int)))) (PreH10 : (1 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= n)) (PreH13 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH14 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (PileIndex pile_sizes q lo)

noncomputable def locate_pile_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) («prefix» : (List Int)) (pre : Int) (n : Int) (q : Int) (lo : Int) (hi : Int) ,
forall (PreH1 : (lo <= (lo + (Z.quot (hi - lo) 2)))) (PreH2 : ((lo + (Z.quot (hi - lo) 2)) < hi)) (PreH3 : (q <= 9223372036854775807)) (PreH4 : (q >= (-9223372036854775808))) (PreH5 : (n <= INT_MAX)) (PreH6 : (n >= INT_MIN)) (PreH7 : (lo < hi)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100000)) (PreH10 : (n = ((@Zlength Int) (pile_sizes)))) (PreH11 : (((@Zlength Int) («prefix»)) = (n + 1))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH13 : (PrefixSums pile_sizes «prefix»)) (PreH14 : (1 <= q)) (PreH15 : (q <= (Znth n «prefix» (0 : Int)))) (PreH16 : (1 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= n)) (PreH19 : ((Znth (lo - 1) «prefix» (0 : Int)) < q)) (PreH20 : (q <= (Znth hi «prefix» (0 : Int)))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ (lo <= (lo + (Z.quot (hi - lo) 2))) ” &&
  “ ((lo + (Z.quot (hi - lo) 2)) < hi) ” &&
  “ (q <= 9223372036854775807) ” &&
  “ (q >= (-9223372036854775808)) ” &&
  “ (n <= INT_MAX) ” &&
  “ (n >= INT_MIN) ” &&
  “ (lo < hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= q) ” &&
  “ (q <= (Znth n «prefix» (0 : Int))) ” &&
  “ (1 <= lo) ” &&
  “ (lo <= hi) ” &&
  “ (hi <= n) ” &&
  “ ((Znth (lo - 1) «prefix» (0 : Int)) < q) ” &&
  “ (q <= (Znth hi «prefix» (0 : Int))) ”
  &&  (((pre + ((lo + (Z.quot (hi - lo) 2)) * sizeof(INT64)))) # Int64 |-> ((Znth (lo + (Z.quot (hi - lo) 2)) «prefix» (0 : Int))))
  ** (int64Array.missing_i pre (lo + (Z.quot (hi - lo) 2)) (0 : Int) (n + 1) «prefix»)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (old_pre0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (old_pre0 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (int64Array.seg_shape pre 1 (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ”
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (int64Array.seg_shape pre (i + 2) (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (int64Array.seg_shape pre (i + 2) (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result_next)) = (i + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int))))) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (i + 1) result_next)
  ** (intArray.seg_shape out (i + 1) m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result_next)) = (i + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int))))) ,
  ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (i + 1) result_next)
  ** (intArray.seg_shape out (i + 1) m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i pile_sizes (0 : Int))) ∧ ((Znth i pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < m)) -> (1 <= (Znth i worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.full_shape pre (n + 1))
|--
  EX old_pre0 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (old_pre0))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (int64Array.seg_shape pre 1 (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH9 : (Pre pile_sizes worm_queries)) (PreH10 : (n = ((@Zlength Int) (pile_sizes)))) (PreH11 : (m = ((@Zlength Int) (worm_queries)))) ,
  (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int))) ”
  &&  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (int64Array.seg_shape pre 1 (n + 1))
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH9 : (Pre pile_sizes worm_queries)) (PreH10 : (n = ((@Zlength Int) (pile_sizes)))) (PreH11 : (m = ((@Zlength Int) (worm_queries)))) ,
  (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  “ (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int))) ”

noncomputable def solver_entail_wit_2_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 100000)) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH8 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH9 : (Pre pile_sizes worm_queries)) (PreH10 : (n = ((@Zlength Int) (pile_sizes)))) (PreH11 : (m = ((@Zlength Int) (worm_queries)))) ,
  (intArray.full_shape out m)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.missing_i_shape pre (0 : Int) (0 : Int) (n + 1))
|--
  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (int64Array.seg_shape pre 1 (n + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int)))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
  ** (int64Array.seg_shape pre 1 (n + 1))
|--
  EX «prefix» : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
  ** (int64Array.seg_shape pre ((0 : Int) + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSumsPrefix pile_sizes ((0 : Int) :: (@List.nil Int)))) ,
  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) 1 ((0 : Int) :: (@List.nil Int)))
|--
  EX «prefix» : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int), EX old_next : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_2)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_2) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) prefix_2)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (intArray.full_shape out m)
|--
  (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
)

noncomputable def solver_entail_wit_4_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
  ** (intArray.full_shape out m)
|--
  (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ((«prefix» ++ (old_next :: (@List.nil Int))))))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  EX prefix_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_next)) = (i + 2)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_next) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (int64Array.seg_shape pre (i + 2) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (int64Array.full pre ((i + 1) + 1) ((@replace_Znth Int) ((i + 1)) (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i pile_sizes (0 : Int)))) ((«prefix» ++ (old_next :: (@List.nil Int))))))
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  EX prefix_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) (prefix_next)) = (i + 2)) ” &&
  “ (PrefixSumsPrefix pile_sizes prefix_next) ”
  &&  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (int64Array.seg_shape pre (i + 2) (n + 1))
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
  ** (int64Array.seg_shape pre (i + 2) (n + 1))
|--
  EX «prefix» : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) «prefix»)
  ** (int64Array.seg_shape pre ((i + 1) + 1) (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) (pre : Int) (prefix_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) (prefix_next)) = (i + 2))) (PreH13 : (PrefixSumsPrefix pile_sizes prefix_next)) ,
  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 2) prefix_next)
|--
  EX «prefix» : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) «prefix»)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.seg_shape pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  TT && emp 
|--
  “ (PrefixSums pile_sizes «prefix») ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH14 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (PrefixSums pile_sizes «prefix»)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int), EX result : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= m) ” &&
  “ (((@Zlength Int) (result)) = (0 : Int)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (0 : Int) result)
  ** (intArray.seg_shape out (0 : Int) m)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  (intArray.full_shape out m)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j (@List.nil Int) (0 : Int)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.seg_shape out (0 : Int) m)
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  (intArray.full_shape out m)
|--
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (0 : Int))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j (@List.nil Int) (0 : Int)))) ”

noncomputable def solver_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  (intArray.full_shape out m)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def solver_entail_wit_8_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) ,
  (intArray.full_shape out m)
|--
  (intArray.seg_shape out (0 : Int) m)

noncomputable def solver_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) i result)
  ** (intArray.seg_shape out i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int), EX result_2 : (List Int), EX old_out : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_2)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_2 (0 : Int)))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) i result_2)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg_shape out (i + 1) m)
|--
  (intArray.missing_i_shape out i i m)
)

noncomputable def solver_entail_wit_9_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i < m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg_shape out (i + 1) m)
|--
  (intArray.missing_i_shape out i i m)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((result ++ (old_out :: (@List.nil Int))))))
  ** (int64Array.full pre (n + 1) «prefix»)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
|--
  EX prefix_2 : (List Int), EX result_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_next)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int)))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (i + 1) result_next)
  ** (intArray.seg_shape out (i + 1) m)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (out : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.full out (i + 1) ((@replace_Znth Int) (i) (retval) ((result ++ (old_out :: (@List.nil Int))))))
  ** (intArray.missing_i_shape out i i m)
|--
  EX result_next : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result_next)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int)))) ”
  &&  (intArray.seg out (0 : Int) (i + 1) result_next)
  ** (intArray.seg_shape out (i + 1) m)
)

noncomputable def solver_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result_next : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result_next)) = (i + 1))) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result_next (0 : Int))))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (i + 1) result_next)
  ** (intArray.seg_shape out (i + 1) m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int), EX result : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes prefix_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= m) ” &&
  “ (((@Zlength Int) (result)) = (i + 1)) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < (i + 1))) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) (i + 1) result)
  ** (intArray.seg_shape out (i + 1) m)
  ** (int64Array.full pre (n + 1) prefix_2)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) i result)
  ** (intArray.seg_shape out i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX result_2 : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.Spec  pile_sizes worm_queries result_2) ”
  &&  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full out m result_2)
  ** (int64Array.full_shape pre (n + 1))
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.Spec  pile_sizes worm_queries result) ”
  &&  (int64Array.full_shape pre (n + 1))
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib.Spec  pile_sizes worm_queries result) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (n : Int) (m : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (i : Int) ,
forall (PreH1 : (i >= m)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  (int64Array.full_shape pre (n + 1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) «prefix» (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) (i + 1) «prefix»)
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |-> (old_next))
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (((piles + (i * sizeof(INT)))) # Int |-> ((Znth i pile_sizes (0 : Int))))
  ** (intArray.missing_i piles i (0 : Int) n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (old_next : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : ((0 : Int) <= i)) (PreH11 : (i < n)) (PreH12 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH13 : (PrefixSumsPrefix pile_sizes «prefix»)) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix pile_sizes «prefix») ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i pre (i + 1) (0 : Int) ((i + 1) + 1) («prefix» ++ (old_next :: (@List.nil Int))))
  ** (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full_shape out m)
  ** (int64Array.missing_i_shape pre (i + 1) (i + 1) (n + 1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result)) = i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.full piles n pile_sizes)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.seg out (0 : Int) i result)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (((queries + (i * sizeof(INT64)))) # Int64 |-> ((Znth i worm_queries (0 : Int))))
  ** (int64Array.missing_i queries i (0 : Int) m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.seg out (0 : Int) i result)
  ** (((out + (i * sizeof(INT)))) # Int |-> (old_out))
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)

noncomputable def solver_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result)) = i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n «prefix» (0 : Int))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ”
) ∨
(
forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH13 : (Pre pile_sizes worm_queries)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (m = ((@Zlength Int) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes «prefix»)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n «prefix» (0 : Int))) ”
)

noncomputable def solver_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH13 : (Pre pile_sizes worm_queries)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (m = ((@Zlength Int) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes «prefix»)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ”

noncomputable def solver_partial_solve_wit_5_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (i <= INT_MAX)) (PreH2 : (m <= INT_MAX)) (PreH3 : (n <= INT_MAX)) (PreH4 : (i >= INT_MIN)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (1 <= m)) (PreH10 : (m <= 100000)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH13 : (Pre pile_sizes worm_queries)) (PreH14 : (n = ((@Zlength Int) (pile_sizes)))) (PreH15 : (m = ((@Zlength Int) (worm_queries)))) (PreH16 : (PrefixSums pile_sizes «prefix»)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < m)) (PreH19 : (((@Zlength Int) (result)) = i)) (PreH20 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** ((( &( "piles" ) )) # Ptr |-> (piles))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "queries" ) )) # Ptr |-> (queries))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "out" ) )) # Ptr |-> (out))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n «prefix» (0 : Int))) ”

noncomputable def solver_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH7 : (Pre pile_sizes worm_queries)) (PreH8 : (n = ((@Zlength Int) (pile_sizes)))) (PreH9 : (m = ((@Zlength Int) (worm_queries)))) (PreH10 : (PrefixSums pile_sizes «prefix»)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i < m)) (PreH13 : (((@Zlength Int) (result)) = i)) (PreH14 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (((@Zlength Int) («prefix»)) = (n + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ (1 <= (Znth i worm_queries (0 : Int))) ” &&
  “ ((Znth i worm_queries (0 : Int)) <= (Znth n «prefix» (0 : Int))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (int64Array.full pre (n + 1) «prefix»)
  ** (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_5_pure (programVariables := programVariables) -> solver_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (pile_sizes : (List Int)) (worm_queries : (List Int)) (piles : Int) (n : Int) (queries : Int) (m : Int) (out : Int) (pre : Int) («prefix» : (List Int)) (result : (List Int)) (old_out : Int) (i : Int) (retval : Int) ,
forall (PreH1 : (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 100000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int))))) (PreH8 : (Pre pile_sizes worm_queries)) (PreH9 : (n = ((@Zlength Int) (pile_sizes)))) (PreH10 : (m = ((@Zlength Int) (worm_queries)))) (PreH11 : (PrefixSums pile_sizes «prefix»)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < m)) (PreH14 : (((@Zlength Int) (result)) = i)) (PreH15 : forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int))))) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (intArray.seg out (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)
|--
  “ (PileIndex pile_sizes (Znth i worm_queries (0 : Int)) retval) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k pile_sizes (0 : Int))) ∧ ((Znth k pile_sizes (0 : Int)) <= 1000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (1 <= (Znth k worm_queries (0 : Int)))) ” &&
  “ (Pre pile_sizes worm_queries) ” &&
  “ (n = ((@Zlength Int) (pile_sizes))) ” &&
  “ (m = ((@Zlength Int) (worm_queries))) ” &&
  “ (PrefixSums pile_sizes «prefix») ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < m) ” &&
  “ (((@Zlength Int) (result)) = i) ” &&
  “ forall (j : Int), ((((0 : Int) <= j) ∧ (j < i)) -> (PileIndex pile_sizes (Znth j worm_queries (0 : Int)) (Znth j result (0 : Int)))) ”
  &&  (((out + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i out i (0 : Int) (i + 1) (result ++ (old_out :: (@List.nil Int))))
  ** (int64Array.full pre (n + 1) «prefix»)
  ** (int64Array.full queries m worm_queries)
  ** (intArray.full piles n pile_sizes)
  ** (intArray.missing_i_shape out i i m)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_locate_pile_safety_wit_1 : locate_pile_safety_wit_1 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_3 : locate_pile_safety_wit_3 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_4 : locate_pile_safety_wit_4 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_5 : locate_pile_safety_wit_5 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_6 : locate_pile_safety_wit_6 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_7 : locate_pile_safety_wit_7 (programVariables := programVariables)
  proof_of_locate_pile_entail_wit_3_1 : locate_pile_entail_wit_3_1 (programVariables := programVariables)
  proof_of_locate_pile_partial_solve_wit_1 : locate_pile_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_11 : solver_safety_wit_11 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_11 : solver_entail_wit_11 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_locate_pile_safety_wit_2 : locate_pile_safety_wit_2 (programVariables := programVariables)
  proof_of_locate_pile_entail_wit_1 : locate_pile_entail_wit_1 (programVariables := programVariables)
  proof_of_locate_pile_entail_wit_2 : locate_pile_entail_wit_2 (programVariables := programVariables)
  proof_of_locate_pile_entail_wit_3_2 : locate_pile_entail_wit_3_2 (programVariables := programVariables)
  proof_of_locate_pile_return_wit_1 : locate_pile_return_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9 : solver_entail_wit_9 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5_pure : solver_partial_solve_wit_5_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_goal
