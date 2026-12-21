import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P039_435B_pasha_maximizes_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((48 <= (Znth i digits (0 : Int))) ∧ ((Znth i digits (0 : Int)) <= 57)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (charArray.full d (n + 1) (digits ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2)) (PreH15 : (GreedySelectionReady cur i k_2)) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "best" ) )) # Int |-> (i))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : (j < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2) + 1))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best)) (PreH20 : (GreedyProgress digits k cur i k_2)) (PreH21 : (GreedySelectionReady cur i k_2)) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((j - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - i)) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) > (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) > (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) <= (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) <= (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) ((j - 1)) ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ ((k_2 - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k_2 - 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) ((j - 1)) ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))))
  ** ((( &( "tmp" ) )) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> (k_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) ((j - 1)) ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - 1)))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) ((j - 1)) ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))))
  ** ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** ((( &( "k" ) )) # Int |-> ((k_2 - 1)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  ((( &( "d" ) )) # Ptr |-> (d))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "k" ) )) # Int |-> (k_2))
  ** (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((48 <= (Znth i digits (0 : Int))) ∧ ((Znth i digits (0 : Int)) <= 57)))) ,
  (charArray.full d (n + 1) (digits ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX cur : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (GreedyProgress digits k cur (0 : Int) k) ” &&
  “ (GreedySelectionReady cur (0 : Int) k) ”
  &&  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((48 <= (Znth i digits (0 : Int))) ∧ ((Znth i digits (0 : Int)) <= 57)))) ,
  TT && emp 
|--
  “ (GreedySelectionReady digits (0 : Int) k) ” &&
  “ (GreedyProgress digits k digits (0 : Int) k) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((48 <= (Znth i digits (0 : Int))) ∧ ((Znth i digits (0 : Int)) <= 57)))) ,
  (GreedySelectionReady digits (0 : Int) k)

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 19)) (PreH3 : ((0 : Int) <= k)) (PreH4 : (k <= 100)) (PreH5 : (n = ((@Zlength Int) (digits)))) (PreH6 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((48 <= (Znth i digits (0 : Int))) ∧ ((Znth i digits (0 : Int)) <= 57)))) ,
  (GreedyProgress digits k digits (0 : Int) k)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX cur_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((i + 1) <= ((i + k_2) + 1)) ” &&
  “ (i <= i) ” &&
  “ (i < (i + 1)) ” &&
  “ (FirstMaximumPrefix cur_2 i (i + 1) i) ” &&
  “ (GreedyProgress digits k cur_2 i k_2) ” &&
  “ (GreedySelectionReady cur_2 i k_2) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (i + 1) i) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 > (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  (FirstMaximumPrefix cur i (i + 1) i)

noncomputable def solver_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) > (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX cur_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((j + 1) <= ((i + k_2) + 1)) ” &&
  “ (i <= j) ” &&
  “ (j < (j + 1)) ” &&
  “ (FirstMaximumPrefix cur_2 i (j + 1) j) ” &&
  “ (GreedyProgress digits k cur_2 i k_2) ” &&
  “ (GreedySelectionReady cur_2 i k_2) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) > (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (j + 1) j) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) > (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (FirstMaximumPrefix cur i (j + 1) j)

noncomputable def solver_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) <= (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX cur_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= n) ” &&
  “ ((j + 1) <= ((i + k_2) + 1)) ” &&
  “ (i <= best) ” &&
  “ (best < (j + 1)) ” &&
  “ (FirstMaximumPrefix cur_2 i (j + 1) best) ” &&
  “ (GreedyProgress digits k cur_2 i k_2) ” &&
  “ (GreedySelectionReady cur_2 i k_2) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) <= (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  “ (FirstMaximumPrefix cur i (j + 1) best) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)) <= (Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int)))) (PreH2 : ((j - i) <= k_2)) (PreH3 : (j < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 19)) (PreH6 : ((0 : Int) < k_2)) (PreH7 : (k_2 <= k)) (PreH8 : (k <= 100)) (PreH9 : (n = ((@Zlength Int) (digits)))) (PreH10 : (((@Zlength Int) (cur)) = n)) (PreH11 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1) <= j)) (PreH17 : (j <= n)) (PreH18 : (j <= ((i + k_2) + 1))) (PreH19 : (i <= best)) (PreH20 : (best < j)) (PreH21 : (FirstMaximumPrefix cur i j best)) (PreH22 : (GreedyProgress digits k cur i k_2)) (PreH23 : (GreedySelectionReady cur i k_2)) ,
  (FirstMaximumPrefix cur i (j + 1) best)

noncomputable def solver_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2) + 1))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best)) (PreH20 : (GreedyProgress digits k cur i k_2)) (PreH21 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX before : (List Int), EX cur_2 : (List Int), EX start_k : Int,
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= best) ” &&
  “ (best <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - best))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur_2 = (move_left (before) (best) (best))) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : (j >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i < n)) (PreH14 : ((i + 1) <= j)) (PreH15 : (j <= n)) (PreH16 : (j <= ((i + k_2) + 1))) (PreH17 : (i <= best)) (PreH18 : (best < j)) (PreH19 : (FirstMaximumPrefix cur i j best)) (PreH20 : (GreedyProgress digits k cur i k_2)) (PreH21 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  EX start_k : Int,
  “ ((cur ++ ((0 : Int) :: (@List.nil Int))) = ((move_left (digits) (best) (best)) ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (((@Zlength Int) ((move_left (digits) (best) (best)))) = ((@Zlength Int) (digits))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) (best)) (0 : Int))) ∧ ((Znth p (move_left (digits) (best) (best)) (0 : Int)) <= 57))) ” &&
  “ (best <= best) ” &&
  “ (best < ((@Zlength Int) (digits))) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - best))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum digits i start_k best) ” &&
  “ (GreedyProgress digits k digits i start_k) ” &&
  “ (GreedySelectionReady digits i start_k) ” &&
  “ (GreedyExchangeClosure digits i start_k best) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((j - i) > k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2) + 1))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best)) (PreH21 : (GreedyProgress digits k cur i k_2)) (PreH22 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX before : (List Int), EX cur_2 : (List Int), EX start_k : Int,
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= best) ” &&
  “ (best <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - best))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur_2 = (move_left (before) (best) (best))) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((j - i) > k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2) + 1))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best)) (PreH21 : (GreedyProgress digits k cur i k_2)) (PreH22 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  EX start_k : Int,
  “ ((cur ++ ((0 : Int) :: (@List.nil Int))) = ((move_left (digits) (best) (best)) ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (((@Zlength Int) ((move_left (digits) (best) (best)))) = ((@Zlength Int) (digits))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) (best)) (0 : Int))) ∧ ((Znth p (move_left (digits) (best) (best)) (0 : Int)) <= 57))) ” &&
  “ (best <= best) ” &&
  “ (best < ((@Zlength Int) (digits))) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - best))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum digits i start_k best) ” &&
  “ (GreedyProgress digits k digits i start_k) ” &&
  “ (GreedySelectionReady digits i start_k) ” &&
  “ (GreedyExchangeClosure digits i start_k best) ”
  &&  emp
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) ((j - 1)) ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))))
|--
  EX before_2 : (List Int), EX cur_2 : (List Int), EX start_k_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k_2) ” &&
  “ (start_k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before_2)) = n) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before_2 (0 : Int))) ∧ ((Znth p before_2 (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= (j - 1)) ” &&
  “ ((j - 1) <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k_2) ” &&
  “ ((k_2 - 1) = (start_k_2 - (best - (j - 1)))) ” &&
  “ ((0 : Int) <= (k_2 - 1)) ” &&
  “ ((k_2 - 1) <= start_k_2) ” &&
  “ (ReachableFirstMaximum before_2 i start_k_2 best) ” &&
  “ (GreedyProgress digits k before_2 i start_k_2) ” &&
  “ (GreedySelectionReady before_2 i start_k_2) ” &&
  “ (GreedyExchangeClosure before_2 i start_k_2 best) ” &&
  “ (cur_2 = (move_left (before_2) (best) ((j - 1)))) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  TT && emp 
|--
  EX start_k_2 : Int,
  “ (((@replace_Znth Int) ((j - 1)) ((Znth j ((move_left (before) (best) (j)) ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j - 1) ((move_left (before) (best) (j)) ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) (((move_left (before) (best) (j)) ++ ((0 : Int) :: (@List.nil Int))))))) = ((move_left (digits) (best) ((j - 1))) ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ ((0 : Int) < start_k_2) ” &&
  “ (start_k_2 <= k) ” &&
  “ (((@Zlength Int) ((move_left (digits) (best) ((j - 1))))) = ((@Zlength Int) (digits))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < ((@Zlength Int) (digits)))) -> ((48 <= (Znth p (move_left (digits) (best) ((j - 1))) (0 : Int))) ∧ ((Znth p (move_left (digits) (best) ((j - 1))) (0 : Int)) <= 57))) ” &&
  “ (i <= (j - 1)) ” &&
  “ ((j - 1) <= best) ” &&
  “ ((best - i) <= start_k_2) ” &&
  “ (((start_k - (best - j)) - 1) = (start_k_2 - (best - (j - 1)))) ” &&
  “ ((0 : Int) <= ((start_k - (best - j)) - 1)) ” &&
  “ (((start_k - (best - j)) - 1) <= start_k_2) ” &&
  “ (ReachableFirstMaximum digits i start_k_2 best) ” &&
  “ (GreedyProgress digits k digits i start_k_2) ” &&
  “ (GreedySelectionReady digits i start_k_2) ” &&
  “ (GreedyExchangeClosure digits i start_k_2 best) ”
  &&  emp
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX cur_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur_2)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur_2 (0 : Int))) ∧ ((Znth p cur_2 (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (GreedyProgress digits k cur_2 (i + 1) k_2) ” &&
  “ (GreedySelectionReady cur_2 (i + 1) k_2) ”
  &&  (charArray.full d (n + 1) (cur_2 ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  TT && emp 
|--
  “ (GreedySelectionReady cur (i + 1) (start_k - (best - j))) ” &&
  “ (GreedyProgress digits k cur (i + 1) (start_k - (best - j))) ” &&
  “ (((@Zlength Int) (cur)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (GreedySelectionReady cur (i + 1) (start_k - (best - j)))

noncomputable def solver_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (GreedyProgress digits k cur (i + 1) (start_k - (best - j)))

noncomputable def solver_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j <= i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (((@Zlength Int) (cur)) = n)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2)) (PreH15 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out : (List Int),
  “ (Spec digits k out) ”
  &&  (charArray.full d (n + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2)) (PreH15 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  “ (Spec digits k cur) ”
  &&  emp
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) <= k_2)) (PreH5 : (k_2 <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (cur)) = n)) (PreH9 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH10 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (GreedyProgress digits k cur i k_2)) (PreH15 : (GreedySelectionReady cur i k_2)) ,
  (Spec digits k cur)

noncomputable def solver_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  EX out : (List Int),
  “ (Spec digits k out) ”
  &&  (charArray.full d (n + 1) (out ++ ((0 : Int) :: (@List.nil Int))))
) ∨
(
forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  TT && emp 
|--
  “ (Spec digits k cur) ”
  &&  emp
)

noncomputable def solver_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) ,
forall (PreH1 : (k_2 <= (0 : Int))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) <= k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (GreedyProgress digits k cur i k_2)) (PreH16 : (GreedySelectionReady cur i k_2)) ,
  (Spec digits k cur)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((j - i) <= k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2) + 1))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best)) (PreH21 : (GreedyProgress digits k cur i k_2)) (PreH22 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((j - i) <= k_2) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (j <= ((i + k_2) + 1)) ” &&
  “ (i <= best) ” &&
  “ (best < j) ” &&
  “ (FirstMaximumPrefix cur i j best) ” &&
  “ (GreedyProgress digits k cur i k_2) ” &&
  “ (GreedySelectionReady cur i k_2) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i d j (0 : Int) (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (cur : (List Int)) (k_2 : Int) (i : Int) (j : Int) (best : Int) ,
forall (PreH1 : ((j - i) <= k_2)) (PreH2 : (j < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 19)) (PreH5 : ((0 : Int) < k_2)) (PreH6 : (k_2 <= k)) (PreH7 : (k <= 100)) (PreH8 : (n = ((@Zlength Int) (digits)))) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((i + 1) <= j)) (PreH16 : (j <= n)) (PreH17 : (j <= ((i + k_2) + 1))) (PreH18 : (i <= best)) (PreH19 : (best < j)) (PreH20 : (FirstMaximumPrefix cur i j best)) (PreH21 : (GreedyProgress digits k cur i k_2)) (PreH22 : (GreedySelectionReady cur i k_2)) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ ((j - i) <= k_2) ” &&
  “ (j < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < k_2) ” &&
  “ (k_2 <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= n) ” &&
  “ (j <= ((i + k_2) + 1)) ” &&
  “ (i <= best) ” &&
  “ (best < j) ” &&
  “ (FirstMaximumPrefix cur i j best) ” &&
  “ (GreedyProgress digits k cur i k_2) ” &&
  “ (GreedySelectionReady cur i k_2) ”
  &&  (((d + (best * sizeof(CHAR)))) # Char |-> ((Znth best (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i d best (0 : Int) (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (j > i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - j))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char |-> ((Znth j (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i d j (0 : Int) (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (j > i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - j))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + ((j - 1) * sizeof(CHAR)))) # Char |-> ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))))
  ** (charArray.missing_i d (j - 1) (0 : Int) (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))
|--
  “ (j > i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - j))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + (j * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i d j (0 : Int) (n + 1) (cur ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (digits : (List Int)) (d : Int) (n : Int) (k : Int) (before : (List Int)) (cur : (List Int)) (start_k : Int) (i : Int) (j : Int) (best : Int) (k_2 : Int) ,
forall (PreH1 : (j > i)) (PreH2 : (1 <= n)) (PreH3 : (n <= 19)) (PreH4 : ((0 : Int) < start_k)) (PreH5 : (start_k <= k)) (PreH6 : (k <= 100)) (PreH7 : (n = ((@Zlength Int) (digits)))) (PreH8 : (((@Zlength Int) (before)) = n)) (PreH9 : (((@Zlength Int) (cur)) = n)) (PreH10 : ((Znth (0 : Int) digits (0 : Int)) ≠ 48)) (PreH11 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57)))) (PreH12 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57)))) (PreH13 : forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57)))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (i <= j)) (PreH17 : (j <= best)) (PreH18 : (best < n)) (PreH19 : ((best - i) <= start_k)) (PreH20 : (k_2 = (start_k - (best - j)))) (PreH21 : ((0 : Int) <= k_2)) (PreH22 : (k_2 <= start_k)) (PreH23 : (ReachableFirstMaximum before i start_k best)) (PreH24 : (GreedyProgress digits k before i start_k)) (PreH25 : (GreedySelectionReady before i start_k)) (PreH26 : (GreedyExchangeClosure before i start_k best)) (PreH27 : (cur = (move_left (before) (best) (j)))) ,
  (charArray.full d (n + 1) ((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))
|--
  “ (j > i) ” &&
  “ (1 <= n) ” &&
  “ (n <= 19) ” &&
  “ ((0 : Int) < start_k) ” &&
  “ (start_k <= k) ” &&
  “ (k <= 100) ” &&
  “ (n = ((@Zlength Int) (digits))) ” &&
  “ (((@Zlength Int) (before)) = n) ” &&
  “ (((@Zlength Int) (cur)) = n) ” &&
  “ ((Znth (0 : Int) digits (0 : Int)) ≠ 48) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p digits (0 : Int))) ∧ ((Znth p digits (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p before (0 : Int))) ∧ ((Znth p before (0 : Int)) <= 57))) ” &&
  “ forall (p : Int), ((((0 : Int) <= p) ∧ (p < n)) -> ((48 <= (Znth p cur (0 : Int))) ∧ ((Znth p cur (0 : Int)) <= 57))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (i <= j) ” &&
  “ (j <= best) ” &&
  “ (best < n) ” &&
  “ ((best - i) <= start_k) ” &&
  “ (k_2 = (start_k - (best - j))) ” &&
  “ ((0 : Int) <= k_2) ” &&
  “ (k_2 <= start_k) ” &&
  “ (ReachableFirstMaximum before i start_k best) ” &&
  “ (GreedyProgress digits k before i start_k) ” &&
  “ (GreedySelectionReady before i start_k) ” &&
  “ (GreedyExchangeClosure before i start_k best) ” &&
  “ (cur = (move_left (before) (best) (j))) ”
  &&  (((d + ((j - 1) * sizeof(CHAR)))) # Char |->_)
  ** (charArray.missing_i d (j - 1) (0 : Int) (n + 1) ((@replace_Znth Int) (j) ((Znth (j - 1) (cur ++ ((0 : Int) :: (@List.nil Int))) (0 : Int))) ((cur ++ ((0 : Int) :: (@List.nil Int))))))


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
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_return_wit_2 : solver_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P039_435B_pasha_maximizes_goal
