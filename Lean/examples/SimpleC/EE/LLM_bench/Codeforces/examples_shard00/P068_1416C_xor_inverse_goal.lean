import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P068_1416C_xor_inverse_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def solve_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= r)) (PreH3 : (r <= n_total)) (PreH4 : (n_total <= 300000)) (PreH5 : ((-1) <= bit)) (PreH6 : (bit < 30)) (PreH7 : (((@Zlength Int) (before)) = n_total)) (PreH8 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH9 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : (CostBound cost_before capacity)) (PreH13 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH14 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  “ ((r - l) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - l)) ”

noncomputable def solve_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit >= (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "ones" ) )) # Int64 |->_)
  ** ((( &( "zeros" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "zeros" ) )) # Int64 |->_)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((0 : Int) <= (Znth i before (0 : Int))) ” &&
  “ (bit <= 31) ” &&
  “ ((0 : Int) <= bit) ”

noncomputable def solve_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) ”
)

noncomputable def solve_safety_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) <= 9223372036854775807) ”

noncomputable def solve_safety_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((-9223372036854775808) <= ((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)) ”

noncomputable def solve_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((ones + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (ones + 1)) ”

noncomputable def solve_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) ”
)

noncomputable def solve_safety_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) <= 9223372036854775807) ”

noncomputable def solve_safety_wit_13_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((-9223372036854775808) <= ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)) ”

noncomputable def solve_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((zeros + 1) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (zeros + 1)) ”

noncomputable def solve_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> ((ones + 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> ((ones + 1)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> ((zeros + 1)))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "zeros" ) )) # Int64 |-> ((zeros + 1)))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= (Znth i before (0 : Int))) ” &&
  “ (bit <= 31) ” &&
  “ ((0 : Int) <= bit) ”

noncomputable def solve_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solve_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solve_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> ((p + 1)))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> ((p + 1)))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= (Znth i before (0 : Int))) ” &&
  “ (bit <= 31) ” &&
  “ ((0 : Int) <= bit) ”

noncomputable def solve_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((p + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (p + 1)) ”

noncomputable def solve_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "p" ) )) # Int |-> ((p + 1)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "p" ) )) # Int |-> ((p + 1)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solve_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((bit - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bit - 1)) ”

noncomputable def solve_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros))) (PreH7 : (p = r)) (PreH8 : ((0 : Int) <= bit)) (PreH9 : (bit < 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : ((-1) <= (bit - 1))) (PreH13 : ((bit - 1) < 30)) (PreH14 : (((@Zlength Int) (partition_before)) = n_total)) (PreH15 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH16 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Int) (first_after)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH20 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH22 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH27 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((bit - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (bit - 1)) ”

noncomputable def solve_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros))) (PreH7 : (p = r)) (PreH8 : ((0 : Int) <= bit)) (PreH9 : (bit < 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : ((-1) <= (bit - 1))) (PreH13 : ((bit - 1) < 30)) (PreH14 : (((@Zlength Int) (partition_before)) = n_total)) (PreH15 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH16 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Int) (first_after)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH20 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH22 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH27 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solve_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX current_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) = (l - l)) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs l l bit (0 : Int) (0 : Int)) ” &&
  “ (CostBound current_costs (capacity + ((l - l) * (l - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) > 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX current_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (0 : Int)) = (l - l)) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ ((0 : Int) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs l l bit (0 : Int) (0 : Int)) ” &&
  “ (CostBound current_costs (capacity + ((l - l) * (l - l)))) ”
  &&  (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
)

noncomputable def solve_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros)))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX current_costs_2 : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ ((0 : Int) <= (ones + 1)) ” &&
  “ ((zeros + (ones + 1)) = ((i + 1) - l)) ” &&
  “ (zeros <= n_total) ” &&
  “ ((ones + 1) <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1) bit zeros (ones + 1)) ” &&
  “ (CostBound current_costs_2 (capacity + (((i + 1) - l) * ((i + 1) - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs_2)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs_2 __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs_2)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l)))) ” &&
  “ (SolveCountPrefix before cost_before current_costs l (i + 1) bit zeros (ones + 1)) ” &&
  “ (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) = (Znth 1 (Znth bit current_costs __default) (0 : Int))) ”
  &&  emp
)

noncomputable def solve_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l))))

noncomputable def solve_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (SolveCountPrefix before cost_before current_costs l (i + 1) bit zeros (ones + 1))

noncomputable def solve_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (((Znth 1 (Znth bit current_costs __default) (0 : Int)) + zeros) = (Znth 1 (Znth bit current_costs __default) (0 : Int)))

noncomputable def solve_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX current_costs_2 : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (zeros + 1)) ” &&
  “ ((0 : Int) <= ones) ” &&
  “ (((zeros + 1) + ones) = ((i + 1) - l)) ” &&
  “ ((zeros + 1) <= n_total) ” &&
  “ (ones <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs_2 l (i + 1) bit (zeros + 1) ones) ” &&
  “ (CostBound current_costs_2 (capacity + (((i + 1) - l) * ((i + 1) - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs_2)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs_2 __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs_2)))
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l)))) ” &&
  “ (SolveCountPrefix before cost_before current_costs l (i + 1) bit (zeros + 1) ones) ” &&
  “ (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) = (Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))) ”
  &&  emp
)

noncomputable def solve_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (CostBound current_costs (capacity + (((i + 1) - l) * ((i + 1) - l))))

noncomputable def solve_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (SolveCountPrefix before cost_before current_costs l (i + 1) bit (zeros + 1) ones)

noncomputable def solve_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) + ones) = (Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)))

noncomputable def solve_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX counted_costs : (List (List Int)), EX scratch_current : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= l) ” &&
  “ (l <= l) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit l l (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth bit current_costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth bit current_costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : (i >= r)) (PreH6 : ((0 : Int) <= l)) (PreH7 : (l <= i)) (PreH8 : (i <= r)) (PreH9 : (r <= n_total)) (PreH10 : (n_total <= 300000)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : ((0 : Int) <= zeros)) (PreH19 : ((0 : Int) <= ones)) (PreH20 : ((zeros + ones) = (i - l))) (PreH21 : (zeros <= n_total)) (PreH22 : (ones <= n_total)) (PreH23 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH24 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  EX counted_costs : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= l) ” &&
  “ (l <= l) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch l r bit l l (0 : Int)) ”
  &&  (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
)

noncomputable def solve_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= (p + 1)) ” &&
  “ ((p + 1) <= (i + 1)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) (p + 1) (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) (0 : Int))

noncomputable def solve_entail_wit_4_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total)

noncomputable def solve_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= (i + 1)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) p (0 : Int)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1) p (0 : Int)) ”
  &&  emp
)

noncomputable def solve_entail_wit_4_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (StablePartitionPrefix before scratch_current l r bit (i + 1) p (0 : Int))

noncomputable def solve_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= p) ” &&
  “ (p <= r) ” &&
  “ (p = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit l p 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit l p 1) ” &&
  “ (p = (l + zeros)) ”
  &&  emp
)

noncomputable def solve_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (StablePartitionPrefix before scratch_current l r bit l p 1)

noncomputable def solve_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (p = (l + zeros))

noncomputable def solve_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (p < r) ” &&
  “ (ones <= 9223372036854775807) ” &&
  “ (zeros <= 9223372036854775807) ” &&
  “ (ones >= (-9223372036854775808)) ” &&
  “ (zeros >= (-9223372036854775808)) ” &&
  “ (mid <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (mid >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p 1) ” &&
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int)) ”
  &&  ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.full a_p n_total before)
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (r <= INT_MAX)) (PreH10 : (l <= INT_MAX)) (PreH11 : (p >= INT_MIN)) (PreH12 : (mid >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (bit >= INT_MIN)) (PreH15 : (r >= INT_MIN)) (PreH16 : (l >= INT_MIN)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= l)) (PreH19 : (l <= i)) (PreH20 : (i <= r)) (PreH21 : (r <= n_total)) (PreH22 : (n_total <= 300000)) (PreH23 : (l <= mid)) (PreH24 : (mid <= p)) (PreH25 : (p <= r)) (PreH26 : (mid = (l + zeros))) (PreH27 : ((0 : Int) <= bit)) (PreH28 : (bit < 30)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH34 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH35 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH36 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH37 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (p < r) ”
  &&  emp
)

noncomputable def solve_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (r <= INT_MAX)) (PreH10 : (l <= INT_MAX)) (PreH11 : (p >= INT_MIN)) (PreH12 : (mid >= INT_MIN)) (PreH13 : (i >= INT_MIN)) (PreH14 : (bit >= INT_MIN)) (PreH15 : (r >= INT_MIN)) (PreH16 : (l >= INT_MIN)) (PreH17 : (i < r)) (PreH18 : ((0 : Int) <= l)) (PreH19 : (l <= i)) (PreH20 : (i <= r)) (PreH21 : (r <= n_total)) (PreH22 : (n_total <= 300000)) (PreH23 : (l <= mid)) (PreH24 : (mid <= p)) (PreH25 : (p <= r)) (PreH26 : (mid = (l + zeros))) (PreH27 : ((0 : Int) <= bit)) (PreH28 : (bit < 30)) (PreH29 : ((0 : Int) <= capacity)) (PreH30 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH33 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH34 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH35 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH36 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH37 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (p < r)

noncomputable def solve_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.mixed_full tmp_p n_total ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))
  ** (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= (p + 1)) ” &&
  “ ((p + 1) <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) (p + 1) 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) 1) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (StablePartitionPrefix before ((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)) l r bit (i + 1) (p + 1) 1)

noncomputable def solve_entail_wit_7_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (p) (((@Option.some Int) ((Znth i before (0 : Int))))) (scratch_current)))) = n_total)

noncomputable def solve_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit (i + 1) p 1) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  TT && emp 
|--
  “ (StablePartitionPrefix before scratch_current l r bit (i + 1) p 1) ”
  &&  emp
)

noncomputable def solve_entail_wit_7_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH21 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) ,
  (StablePartitionPrefix before scratch_current l r bit (i + 1) p 1)

noncomputable def solve_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current : (List Int), EX partitioned : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((l < r) -> ((((Znth l scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (l - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (l - l) partitioned (0 : Int)))) ∧ ((Znth (l - l) partitioned (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r l) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current : (List Int), EX partitioned : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= l) ” &&
  “ (l <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((l < r) -> ((((Znth l scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (l - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (l - l) partitioned (0 : Int)))) ∧ ((Znth (l - l) partitioned (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r l) ”
  &&  (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

noncomputable def solve_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (counted_costs : (List (List Int))) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i < r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned_2 (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned_2 (0 : Int))))
  ** (intArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current_2)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (counted_costs : (List (List Int))) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  TT && emp 
|--
  EX partitioned_2 : (List Int),
  “ ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned_2 (0 : Int))))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned_2 (0 : Int)) <= 1000000000) ” &&
  “ (PartitionCopyBack before current partitioned_2 l r i) ”
  &&  emp
)

noncomputable def solve_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int)))))) (PreH29 : ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH34 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned (0 : Int))))
  ** (intArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i < r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) = (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((Znth (i - l) partitioned (0 : Int)) <= INT_MAX)) (PreH2 : ((Znth (i - l) partitioned (0 : Int)) >= INT_MIN)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i < r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= mid)) (PreH9 : (mid <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : (p = r)) (PreH12 : ((0 : Int) <= bit)) (PreH13 : (bit < 30)) (PreH14 : ((0 : Int) <= capacity)) (PreH15 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH16 : ((-1) <= (bit - 1))) (PreH17 : ((bit - 1) < 30)) (PreH18 : (((@Zlength Int) (before)) = n_total)) (PreH19 : (((@Zlength Int) (current)) = n_total)) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH21 : (mid <= ((@Zlength Int) (current)))) (PreH22 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH23 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH24 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH25 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH30 : ((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int)))))) (PreH31 : ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) (PreH32 : ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH34 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH36 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (((tmp_p + (i * sizeof(INT)))) # Int |-> ((Znth (i - l) partitioned (0 : Int))))
  ** (intArray.mixed_missing_i tmp_p i (0 : Int) ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i < r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ ((Znth i scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) = (Znth (i - l) partitioned_2 (0 : Int))) ” &&
  “ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int))) ” &&
  “ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r i) ”
  &&  (intArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

noncomputable def solve_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (((i + 1) < r) -> ((((Znth (i + 1) scratch_current_2 __default_2) = ((@Option.some Int) ((Znth ((i + 1) - l) partitioned_2 (0 : Int))))) ∧ ((0 : Int) <= (Znth ((i + 1) - l) partitioned_2 (0 : Int)))) ∧ ((Znth ((i + 1) - l) partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1)) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) ((@replace_Znth Int) (i) (value) (current)))
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  EX counted_costs_2 : (List (List Int)), EX scratch_current_2 : (List (Option Int)), EX current_2 : (List Int), EX partitioned_2 : (List Int),
  “ ((0 : Int) <= l) ” &&
  “ (l <= (i + 1)) ” &&
  “ ((i + 1) <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current_2)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current_2)) = ((@Zlength Int) (current_2))) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs_2)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs_2 __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs_2 __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs_2 __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current_2)))) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned_2)))) -> (((0 : Int) <= (Znth k partitioned_2 (0 : Int))) ∧ ((Znth k partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current_2 __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (((i + 1) < r) -> ((((Znth (i + 1) scratch_current_2 __default_2) = ((@Option.some Int) ((Znth ((i + 1) - l) partitioned_2 (0 : Int))))) ∧ ((0 : Int) <= (Znth ((i + 1) - l) partitioned_2 (0 : Int)))) ∧ ((Znth ((i + 1) - l) partitioned_2 (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (CostBound counted_costs_2 (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current_2 l r bit r p 1) ” &&
  “ (PartitionCopyBack before current_2 partitioned_2 l r (i + 1)) ”
  &&  (intArray.full a_p ((@Zlength Int) (current_2)) current_2)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current_2)) scratch_current_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs_2)
)

noncomputable def solve_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect current after counted_costs cost_after l mid (bit - 1))) (PreH2 : (CostBound cost_after ((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * (mid - l)) * (mid - l))))) (PreH3 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth i_2 after (0 : Int))) ∧ ((Znth i_2 after (0 : Int)) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros))) (PreH13 : (p = r)) (PreH14 : ((0 : Int) <= bit)) (PreH15 : (bit < 30)) (PreH16 : ((0 : Int) <= capacity)) (PreH17 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH18 : ((-1) <= (bit - 1))) (PreH19 : ((bit - 1) < 30)) (PreH20 : (((@Zlength Int) (before)) = n_total)) (PreH21 : (((@Zlength Int) (current)) = n_total)) (PreH22 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH23 : (mid <= ((@Zlength Int) (current)))) (PreH24 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH25 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH26 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH27 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH32 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH34 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH36 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX partition_before : (List Int), EX partitioned_2 : (List Int), EX partition_scratch : (List (Option Int)), EX counted_costs_2 : (List (List Int)), EX first_after : (List Int), EX first_scratch : (List (Option Int)), EX first_cost : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned_2 l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect current after counted_costs cost_after l mid (bit - 1))) (PreH2 : (CostBound cost_after ((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * (mid - l)) * (mid - l))))) (PreH3 : forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth i_2 after (0 : Int))) ∧ ((Znth i_2 after (0 : Int)) <= 1000000000)))) (PreH4 : (i >= r)) (PreH5 : ((0 : Int) <= l)) (PreH6 : (l <= i)) (PreH7 : (i <= r)) (PreH8 : (r <= n_total)) (PreH9 : (n_total <= 300000)) (PreH10 : (l <= mid)) (PreH11 : (mid <= r)) (PreH12 : (mid = (l + zeros))) (PreH13 : (p = r)) (PreH14 : ((0 : Int) <= bit)) (PreH15 : (bit < 30)) (PreH16 : ((0 : Int) <= capacity)) (PreH17 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH18 : ((-1) <= (bit - 1))) (PreH19 : ((bit - 1) < 30)) (PreH20 : (((@Zlength Int) (before)) = n_total)) (PreH21 : (((@Zlength Int) (current)) = n_total)) (PreH22 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH23 : (mid <= ((@Zlength Int) (current)))) (PreH24 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH25 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH26 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH27 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH28 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH29 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH31 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH32 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH33 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH34 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH35 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH36 : (PartitionCopyBack before current partitioned l r i)) ,
  (intArray.full a_p ((@Zlength Int) (current)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX partition_before : (List Int), EX partitioned_2 : (List Int), EX partition_scratch : (List (Option Int)), EX counted_costs_2 : (List (List Int)), EX first_after : (List Int), EX first_scratch : (List (Option Int)), EX first_cost : (List (List Int)),
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned_2)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned_2 (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs_2 l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned_2 l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs_2 first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
)

noncomputable def solve_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit < (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX after : (List Int), EX scratch_after : (List (Option Int)), EX cost_after : (List (List Int)),
  “ (SolveEffect before after cost_before cost_after l r bit) ” &&
  “ (CostBound cost_after (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total after)
  ** (intArray.mixed_full tmp_p n_total scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit < (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ (SolveEffect before before cost_before cost_before l r bit) ”
  &&  emp
)

noncomputable def solve_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit < (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l))))

noncomputable def solve_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (bit < (0 : Int))) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : ((-1) <= bit)) (PreH7 : (bit < 30)) (PreH8 : (((@Zlength Int) (before)) = n_total)) (PreH9 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH10 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (CostBound cost_before capacity)) (PreH14 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH15 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (SolveEffect before before cost_before cost_before l r bit)

noncomputable def solve_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_before)
|--
  EX after : (List Int), EX scratch_after : (List (Option Int)), EX cost_after : (List (List Int)),
  “ (SolveEffect before after cost_before cost_after l r bit) ” &&
  “ (CostBound cost_after (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total after)
  ** (intArray.mixed_full tmp_p n_total scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
) ∨
(
forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ (SolveEffect before before cost_before cost_before l r bit) ”
  &&  emp
)

noncomputable def solve_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (CostBound cost_before (capacity + (((bit + 1) * (r - l)) * (r - l))))

noncomputable def solve_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((r - l) <= 1)) (PreH2 : (bit >= (0 : Int))) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((-1) <= bit)) (PreH8 : (bit < 30)) (PreH9 : (((@Zlength Int) (before)) = n_total)) (PreH10 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH11 : (((@Zlength (List Int)) (cost_before)) = 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (CostBound cost_before capacity)) (PreH15 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b cost_before __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b cost_before __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b cost_before __default) (0 : Int)))))) (PreH16 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i before (0 : Int))) ∧ ((Znth i before (0 : Int)) <= 1000000000)))) ,
  (SolveEffect before before cost_before cost_before l r bit)

noncomputable def solve_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect first_after after first_cost cost_after mid r (bit - 1))) (PreH2 : (CostBound cost_after (((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))) + ((((bit - 1) + 1) * (r - mid)) * (r - mid))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : ((0 : Int) <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (partition_before)) = n_total)) (PreH18 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH19 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Int) (first_after)) = n_total)) (PreH21 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH22 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH29 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH30 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX after_2 : (List Int), EX scratch_after_2 : (List (Option Int)), EX cost_after_2 : (List (List Int)),
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit) ” &&
  “ (CostBound cost_after_2 (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after_2 (0 : Int))) ∧ ((Znth i after_2 (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total after_2)
  ** (intArray.mixed_full tmp_p n_total scratch_after_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2)
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (SolveEffect first_after after first_cost cost_after mid r (bit - 1))) (PreH2 : (CostBound cost_after (((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))) + ((((bit - 1) + 1) * (r - mid)) * (r - mid))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : ((0 : Int) <= l)) (PreH5 : (l <= mid)) (PreH6 : (mid <= r)) (PreH7 : (r <= n_total)) (PreH8 : (n_total <= 300000)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (partition_before)) = n_total)) (PreH18 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH19 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH20 : (((@Zlength Int) (first_after)) = n_total)) (PreH21 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH22 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH26 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH27 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH28 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH29 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH30 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  (intArray.full a_p ((@Zlength Int) (first_after)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
|--
  EX after_2 : (List Int), EX scratch_after_2 : (List (Option Int)), EX cost_after_2 : (List (List Int)),
  “ (SolveEffect before after_2 cost_before cost_after_2 l r bit) ” &&
  “ (CostBound cost_after_2 (capacity + (((bit + 1) * (r - l)) * (r - l)))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n_total)) -> (((0 : Int) <= (Znth i after_2 (0 : Int))) ∧ ((Znth i after_2 (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_p n_total after_2)
  ** (intArray.mixed_full tmp_p n_total scratch_after_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after_2)
)

noncomputable def solve_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (scratch : (List (Option Int))) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (current_costs : (List (List Int))) (i : Int) (zeros : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : ((0 : Int) <= bit)) (PreH8 : (bit < 30)) (PreH9 : ((0 : Int) <= capacity)) (PreH10 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH11 : (((@Zlength Int) (before)) = n_total)) (PreH12 : (((@Zlength (Option Int)) (scratch)) = n_total)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH14 : ((0 : Int) <= zeros)) (PreH15 : ((0 : Int) <= ones)) (PreH16 : ((zeros + ones) = (i - l))) (PreH17 : (zeros <= n_total)) (PreH18 : (ones <= n_total)) (PreH19 : (SolveCountPrefix before cost_before current_costs l i bit zeros ones)) (PreH20 : (CostBound current_costs (capacity + ((i - l) * (i - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))
|--
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= zeros) ” &&
  “ ((0 : Int) <= ones) ” &&
  “ ((zeros + ones) = (i - l)) ” &&
  “ (zeros <= n_total) ” &&
  “ (ones <= n_total) ” &&
  “ (SolveCountPrefix before cost_before current_costs l i bit zeros ones) ” &&
  “ (CostBound current_costs (capacity + ((i - l) * (i - l)))) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |-> ((Znth i before (0 : Int))))
  ** (intArray.missing_i a_p i (0 : Int) n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch)
  ** (int64Array2.full ( &( "cost" ) ) bit 2 ((@sublist (List Int)) ((0 : Int)) (bit) (current_costs)))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth bit current_costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (bit * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth bit current_costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((bit + 1) * (sizeof(INT64) * 2))) ((30 - bit) - 1) 2 ((@sublist (List Int)) ((bit + 1)) (30) (current_costs)))

noncomputable def solve_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= p)) (PreH8 : (p <= i)) (PreH9 : ((0 : Int) <= bit)) (PreH10 : (bit < 30)) (PreH11 : ((0 : Int) <= capacity)) (PreH12 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH13 : (((@Zlength Int) (before)) = n_total)) (PreH14 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH16 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH17 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH18 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= i) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p (0 : Int)) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |-> ((Znth i before (0 : Int))))
  ** (intArray.missing_i a_p i (0 : Int) n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int)) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= i) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p (0 : Int)) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |-> ((Znth i before (0 : Int))))
  ** (intArray.missing_i a_p i (0 : Int) n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (p : Int) (ones : Int) (zeros : Int) ,
forall (PreH1 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int))) (PreH2 : (i < r)) (PreH3 : ((0 : Int) <= l)) (PreH4 : (l <= i)) (PreH5 : (i <= r)) (PreH6 : (r <= n_total)) (PreH7 : (n_total <= 300000)) (PreH8 : (l <= p)) (PreH9 : (p <= i)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : (((@Zlength Int) (before)) = n_total)) (PreH15 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH16 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH17 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH18 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH19 : (StablePartitionPrefix before scratch_current l r bit i p (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) = (0 : Int)) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= p) ” &&
  “ (p <= i) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p (0 : Int)) ”
  &&  (((tmp_p + (p * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i tmp_p p (0 : Int) n_total scratch_current)
  ** (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (i < r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= p)) (PreH9 : (p <= r)) (PreH10 : (mid = (l + zeros))) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : (((@Zlength Int) (before)) = n_total)) (PreH16 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH18 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH19 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH20 : (StablePartitionPrefix before scratch_current l r bit i p 1)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p n_total before)
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p 1) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |-> ((Znth i before (0 : Int))))
  ** (intArray.missing_i a_p i (0 : Int) n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (p < r) ” &&
  “ (ones <= 9223372036854775807) ” &&
  “ (zeros <= 9223372036854775807) ” &&
  “ (ones >= (-9223372036854775808)) ” &&
  “ (zeros >= (-9223372036854775808)) ” &&
  “ (mid <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (mid >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p 1) ” &&
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int)) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |-> ((Znth i before (0 : Int))))
  ** (intArray.missing_i a_p i (0 : Int) n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (i : Int) (mid : Int) (p : Int) (zeros : Int) (ones : Int) ,
forall (PreH1 : (p < r)) (PreH2 : (ones <= 9223372036854775807)) (PreH3 : (zeros <= 9223372036854775807)) (PreH4 : (ones >= (-9223372036854775808))) (PreH5 : (zeros >= (-9223372036854775808))) (PreH6 : (mid <= INT_MAX)) (PreH7 : (i <= INT_MAX)) (PreH8 : (bit <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (mid >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (l >= INT_MIN)) (PreH14 : (i < r)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= i)) (PreH17 : (i <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (l <= mid)) (PreH21 : (mid <= p)) (PreH22 : (p <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : ((0 : Int) <= bit)) (PreH25 : (bit < 30)) (PreH26 : ((0 : Int) <= capacity)) (PreH27 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH28 : (((@Zlength Int) (before)) = n_total)) (PreH29 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH30 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000)))) (PreH31 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH32 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH33 : (StablePartitionPrefix before scratch_current l r bit i p 1)) (PreH34 : ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int))) ,
  (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p n_total scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (p < r) ” &&
  “ (ones <= 9223372036854775807) ” &&
  “ (zeros <= 9223372036854775807) ” &&
  “ (ones >= (-9223372036854775808)) ” &&
  “ (zeros >= (-9223372036854775808)) ” &&
  “ (mid <= INT_MAX) ” &&
  “ (i <= INT_MAX) ” &&
  “ (bit <= INT_MAX) ” &&
  “ (l <= INT_MAX) ” &&
  “ (mid >= INT_MIN) ” &&
  “ (i >= INT_MIN) ” &&
  “ (bit >= INT_MIN) ” &&
  “ (l >= INT_MIN) ” &&
  “ (i < r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= p) ” &&
  “ (p <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k before (0 : Int))) ∧ ((Znth k before (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit i p 1) ” &&
  “ ((Z.land (Z.shiftr (Znth i before (0 : Int)) bit) 1) ≠ (0 : Int)) ”
  &&  (((tmp_p + (p * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i tmp_p p (0 : Int) n_total scratch_current)
  ** (intArray.full a_p n_total before)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (value : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= i)) (PreH3 : (i < r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (l <= mid)) (PreH7 : (mid <= r)) (PreH8 : (mid = (l + zeros))) (PreH9 : (p = r)) (PreH10 : ((0 : Int) <= bit)) (PreH11 : (bit < 30)) (PreH12 : ((0 : Int) <= capacity)) (PreH13 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH14 : ((-1) <= (bit - 1))) (PreH15 : ((bit - 1) < 30)) (PreH16 : (((@Zlength Int) (before)) = n_total)) (PreH17 : (((@Zlength Int) (current)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH19 : (mid <= ((@Zlength Int) (current)))) (PreH20 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH21 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH22 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH23 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH24 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH28 : ((Znth i scratch_current __default_2) = ((@Option.some Int) (value)))) (PreH29 : (value = (Znth (i - l) partitioned (0 : Int)))) (PreH30 : ((0 : Int) <= value)) (PreH31 : (value <= 1000000000)) (PreH32 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH33 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH34 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH35 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i < r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((Znth i scratch_current __default_2) = ((@Option.some Int) (value))) ” &&
  “ (value = (Znth (i - l) partitioned (0 : Int))) ” &&
  “ ((0 : Int) <= value) ” &&
  “ (value <= 1000000000) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r i) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i a_p i (0 : Int) ((@Zlength Int) (current)) current)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_9_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) ” &&
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : (p = r)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (bit < 30)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH29 : ((-1) <= (bit - 1))) (PreH30 : ((bit - 1) < 30)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength Int) (current)) = n_total)) (PreH33 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Int) (current)))) (PreH35 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH36 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH37 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH38 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH45 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH47 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ” &&
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) ”
)

noncomputable def solve_partial_solve_wit_9_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : (p = r)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (bit < 30)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH29 : ((-1) <= (bit - 1))) (PreH30 : ((bit - 1) < 30)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength Int) (current)) = n_total)) (PreH33 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Int) (current)))) (PreH35 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH36 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH37 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH38 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH45 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH47 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ”

noncomputable def solve_partial_solve_wit_9_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : (i >= r)) (PreH16 : ((0 : Int) <= l)) (PreH17 : (l <= i)) (PreH18 : (i <= r)) (PreH19 : (r <= n_total)) (PreH20 : (n_total <= 300000)) (PreH21 : (l <= mid)) (PreH22 : (mid <= r)) (PreH23 : (mid = (l + zeros))) (PreH24 : (p = r)) (PreH25 : ((0 : Int) <= bit)) (PreH26 : (bit < 30)) (PreH27 : ((0 : Int) <= capacity)) (PreH28 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH29 : ((-1) <= (bit - 1))) (PreH30 : ((bit - 1) < 30)) (PreH31 : (((@Zlength Int) (before)) = n_total)) (PreH32 : (((@Zlength Int) (current)) = n_total)) (PreH33 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH34 : (mid <= ((@Zlength Int) (current)))) (PreH35 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH36 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH37 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH38 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH39 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH40 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH41 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH42 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH43 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH44 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH45 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH46 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH47 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * ((l + zeros) - l)) * ((l + zeros) - l))) <= 9223372036854775807) ”

noncomputable def solve_partial_solve_wit_9_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (counted_costs : (List (List Int))) (scratch_current : (List (Option Int))) (current : (List Int)) (partitioned : (List Int)) (i : Int) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (i >= r)) (PreH2 : ((0 : Int) <= l)) (PreH3 : (l <= i)) (PreH4 : (i <= r)) (PreH5 : (r <= n_total)) (PreH6 : (n_total <= 300000)) (PreH7 : (l <= mid)) (PreH8 : (mid <= r)) (PreH9 : (mid = (l + zeros))) (PreH10 : (p = r)) (PreH11 : ((0 : Int) <= bit)) (PreH12 : (bit < 30)) (PreH13 : ((0 : Int) <= capacity)) (PreH14 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH15 : ((-1) <= (bit - 1))) (PreH16 : ((bit - 1) < 30)) (PreH17 : (((@Zlength Int) (before)) = n_total)) (PreH18 : (((@Zlength Int) (current)) = n_total)) (PreH19 : (((@Zlength (Option Int)) (scratch_current)) = n_total)) (PreH20 : (mid <= ((@Zlength Int) (current)))) (PreH21 : (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current)))) (PreH22 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH23 : (((@Zlength (List Int)) (counted_costs)) = 30)) (PreH24 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int)))))) (PreH25 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH26 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH27 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000)))) (PreH28 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH29 : ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000)))) (PreH30 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH31 : (CostBound counted_costs (capacity + ((r - l) * (r - l))))) (PreH32 : (StablePartitionPrefix before scratch_current l r bit r p 1)) (PreH33 : (PartitionCopyBack before current partitioned l r i)) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)
|--
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (current)) <= 300000) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (current)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (List Int)) (counted_costs)) = 30) ” &&
  “ ((0 : Int) <= (capacity + ((r - l) * (r - l)))) ” &&
  “ (((capacity + ((r - l) * (r - l))) + ((((bit - 1) + 1) * (mid - l)) * (mid - l))) <= 9223372036854775807) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int))))) ” &&
  “ forall (i_2 : Int), ((((0 : Int) <= i_2) ∧ (i_2 < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth i_2 current (0 : Int))) ∧ ((Znth i_2 current (0 : Int)) <= 1000000000))) ” &&
  “ (i >= r) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= i) ” &&
  “ (i <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (before)) = n_total) ” &&
  “ (((@Zlength Int) (current)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = n_total) ” &&
  “ (mid <= ((@Zlength Int) (current))) ” &&
  “ (((@Zlength (Option Int)) (scratch_current)) = ((@Zlength Int) (current))) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (List Int)) (counted_costs)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b counted_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b counted_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b counted_costs __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (current)))) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (partitioned)))) -> (((0 : Int) <= (Znth k partitioned (0 : Int))) ∧ ((Znth k partitioned (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k scratch_current __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ ((i < r) -> ((((Znth i scratch_current __default_2) = ((@Option.some Int) ((Znth (i - l) partitioned (0 : Int))))) ∧ ((0 : Int) <= (Znth (i - l) partitioned (0 : Int)))) ∧ ((Znth (i - l) partitioned (0 : Int)) <= 1000000000))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (CostBound counted_costs (capacity + ((r - l) * (r - l)))) ” &&
  “ (StablePartitionPrefix before scratch_current l r bit r p 1) ” &&
  “ (PartitionCopyBack before current partitioned l r i) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (current)) current)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (current)) scratch_current)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 counted_costs)

noncomputable def solve_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  solve_partial_solve_wit_9_pure (programVariables := programVariables) -> solve_partial_solve_wit_9_aux (programVariables := programVariables)

noncomputable def solve_partial_solve_wit_10_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros))) (PreH7 : (p = r)) (PreH8 : ((0 : Int) <= bit)) (PreH9 : (bit < 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : ((-1) <= (bit - 1))) (PreH13 : ((bit - 1) < 30)) (PreH14 : (((@Zlength Int) (partition_before)) = n_total)) (PreH15 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH16 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Int) (first_after)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH20 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH22 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH27 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) ” &&
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) ”
) ∨
(
forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros))) (PreH21 : (p = r)) (PreH22 : ((0 : Int) <= bit)) (PreH23 : (bit < 30)) (PreH24 : ((0 : Int) <= capacity)) (PreH25 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH26 : ((-1) <= (bit - 1))) (PreH27 : ((bit - 1) < 30)) (PreH28 : (((@Zlength Int) (partition_before)) = n_total)) (PreH29 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH30 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Int) (first_after)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH34 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH41 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) ” &&
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) ”
)

noncomputable def solve_partial_solve_wit_10_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros))) (PreH21 : (p = r)) (PreH22 : ((0 : Int) <= bit)) (PreH23 : (bit < 30)) (PreH24 : ((0 : Int) <= capacity)) (PreH25 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH26 : ((-1) <= (bit - 1))) (PreH27 : ((bit - 1) < 30)) (PreH28 : (((@Zlength Int) (partition_before)) = n_total)) (PreH29 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH30 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Int) (first_after)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH34 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH41 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l)))) ”

noncomputable def solve_partial_solve_wit_10_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : (ones <= 9223372036854775807)) (PreH2 : (zeros <= 9223372036854775807)) (PreH3 : (ones >= (-9223372036854775808))) (PreH4 : (zeros >= (-9223372036854775808))) (PreH5 : (p <= INT_MAX)) (PreH6 : (mid <= INT_MAX)) (PreH7 : (bit <= INT_MAX)) (PreH8 : (r <= INT_MAX)) (PreH9 : (l <= INT_MAX)) (PreH10 : (p >= INT_MIN)) (PreH11 : (mid >= INT_MIN)) (PreH12 : (bit >= INT_MIN)) (PreH13 : (r >= INT_MIN)) (PreH14 : (l >= INT_MIN)) (PreH15 : ((0 : Int) <= l)) (PreH16 : (l <= mid)) (PreH17 : (mid <= r)) (PreH18 : (r <= n_total)) (PreH19 : (n_total <= 300000)) (PreH20 : (mid = (l + zeros))) (PreH21 : (p = r)) (PreH22 : ((0 : Int) <= bit)) (PreH23 : (bit < 30)) (PreH24 : ((0 : Int) <= capacity)) (PreH25 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH26 : ((-1) <= (bit - 1))) (PreH27 : ((bit - 1) < 30)) (PreH28 : (((@Zlength Int) (partition_before)) = n_total)) (PreH29 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH30 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH31 : (((@Zlength Int) (first_after)) = n_total)) (PreH32 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH33 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH34 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH35 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH36 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH37 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH38 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH39 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH40 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH41 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "bit" ) )) # Int |-> (bit))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "zeros" ) )) # Int64 |-> (zeros))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "ones" ) )) # Int64 |-> (ones))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * ((l + zeros) - l)) * ((l + zeros) - l))) + ((((bit - 1) + 1) * (r - (l + zeros))) * (r - (l + zeros)))) <= 9223372036854775807) ”

noncomputable def solve_partial_solve_wit_10_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n_total : Int) (a_p : Int) (tmp_p : Int) (capacity : Int) (before : (List Int)) (cost_before : (List (List Int))) (l : Int) (r : Int) (bit : Int) (partition_before : (List Int)) (partitioned : (List Int)) (partition_scratch : (List (Option Int))) (counted_costs : (List (List Int))) (first_after : (List Int)) (first_scratch : (List (Option Int))) (first_cost : (List (List Int))) (mid : Int) (zeros : Int) (p : Int) (ones : Int) ,
forall (__default : (List Int)),
forall (__default_2 : (Option Int)),
forall (PreH1 : ((0 : Int) <= l)) (PreH2 : (l <= mid)) (PreH3 : (mid <= r)) (PreH4 : (r <= n_total)) (PreH5 : (n_total <= 300000)) (PreH6 : (mid = (l + zeros))) (PreH7 : (p = r)) (PreH8 : ((0 : Int) <= bit)) (PreH9 : (bit < 30)) (PreH10 : ((0 : Int) <= capacity)) (PreH11 : ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807)) (PreH12 : ((-1) <= (bit - 1))) (PreH13 : ((bit - 1) < 30)) (PreH14 : (((@Zlength Int) (partition_before)) = n_total)) (PreH15 : (((@Zlength Int) (partitioned)) = (r - l))) (PreH16 : (((@Zlength (Option Int)) (partition_scratch)) = n_total)) (PreH17 : (((@Zlength Int) (first_after)) = n_total)) (PreH18 : (((@Zlength (Option Int)) (first_scratch)) = n_total)) (PreH19 : (((@Zlength (List Int)) (first_cost)) = 30)) (PreH20 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int)))))) (PreH21 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000)))) (PreH22 : forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int))))))) (PreH23 : (SolveCountPrefix before cost_before counted_costs l r bit zeros ones)) (PreH24 : (StablePartitionPrefix before partition_scratch l r bit r p 1)) (PreH25 : (PartitionCopyBack before partition_before partitioned l r r)) (PreH26 : (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1))) (PreH27 : (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)
|--
  “ ((0 : Int) <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= ((@Zlength Int) (first_after))) ” &&
  “ (((@Zlength Int) (first_after)) <= 300000) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (first_after)) = ((@Zlength Int) (first_after))) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = ((@Zlength Int) (first_after))) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ ((0 : Int) <= ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ” &&
  “ ((((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l))) + ((((bit - 1) + 1) * (r - mid)) * (r - mid))) <= 9223372036854775807) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (first_after)))) -> (((0 : Int) <= (Znth i first_after (0 : Int))) ∧ ((Znth i first_after (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l <= mid) ” &&
  “ (mid <= r) ” &&
  “ (r <= n_total) ” &&
  “ (n_total <= 300000) ” &&
  “ (mid = (l + zeros)) ” &&
  “ (p = r) ” &&
  “ ((0 : Int) <= bit) ” &&
  “ (bit < 30) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ ((capacity + (((bit + 1) * (r - l)) * (r - l))) <= 9223372036854775807) ” &&
  “ ((-1) <= (bit - 1)) ” &&
  “ ((bit - 1) < 30) ” &&
  “ (((@Zlength Int) (partition_before)) = n_total) ” &&
  “ (((@Zlength Int) (partitioned)) = (r - l)) ” &&
  “ (((@Zlength (Option Int)) (partition_scratch)) = n_total) ” &&
  “ (((@Zlength Int) (first_after)) = n_total) ” &&
  “ (((@Zlength (Option Int)) (first_scratch)) = n_total) ” &&
  “ (((@Zlength (List Int)) (first_cost)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b first_cost __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b first_cost __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b first_cost __default) (0 : Int))))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n_total)) -> (((0 : Int) <= (Znth k first_after (0 : Int))) ∧ ((Znth k first_after (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), (((l <= k) ∧ (k < r)) -> ((Znth k partition_scratch __default_2) = ((@Option.some Int) ((Znth (k - l) partitioned (0 : Int)))))) ” &&
  “ (SolveCountPrefix before cost_before counted_costs l r bit zeros ones) ” &&
  “ (StablePartitionPrefix before partition_scratch l r bit r p 1) ” &&
  “ (PartitionCopyBack before partition_before partitioned l r r) ” &&
  “ (SolveEffect partition_before first_after counted_costs first_cost l mid (bit - 1)) ” &&
  “ (CostBound first_cost ((capacity + ((r - l) * (r - l))) + ((bit * (mid - l)) * (mid - l)))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (first_after)) first_after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (first_after)) first_scratch)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 first_cost)

noncomputable def solve_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  solve_partial_solve_wit_10_pure (programVariables := programVariables) -> solve_partial_solve_wit_10_aux (programVariables := programVariables)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.mixed_full retval_2 n cells_2)
  ** (intArray.mixed_full retval n cells)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "tmp" ) )) # Ptr |-> (retval_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.mixed_full a_p n ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))
  ** (intArray.full input n input_values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.mixed_full a_p n ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))
  ** (intArray.full input n input_values)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (30 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 30) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((b + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b + 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH5 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH6 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH7 : (CostBound zero_costs (0 : Int))) (PreH8 : (((30 * n) * n) <= 9223372036854775807)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH5 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH6 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH7 : (CostBound zero_costs (0 : Int))) (PreH8 : (((30 * n) * n) <= 9223372036854775807)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (29 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 29) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "inv" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "x" ) )) # Int |->_)
  ** ((( &( "inv" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "b" ) )) # Int |->_)
  ** ((( &( "x" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "inv" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b <= 30)) (PreH6 : ((0 : Int) <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Int) (current)) = n)) (PreH11 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (30 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 30) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b < 30)) (PreH6 : ((0 : Int) <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Int) (current)) = n)) (PreH11 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : ((0 : Int) <= b)) (PreH5 : (b < 30)) (PreH6 : ((0 : Int) <= inv)) (PreH7 : (inv <= 90000000000)) (PreH8 : ((0 : Int) <= x)) (PreH9 : (x < 1073741824)) (PreH10 : (((@Zlength Int) (current)) = n)) (PreH11 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH14 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_20_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_20_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((-9223372036854775808) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((Z.shiftl 1 b) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 b)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (b <= 31) ” &&
  “ ((0 : Int) <= b) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((Z.shiftl 1 b) <= ((Z.pow (2) (31)) - 1)) ” &&
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 b)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (b <= 31) ” &&
  “ ((0 : Int) <= b) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((Z.shiftl 1 b) <= ((Z.pow (2) (31)) - 1)) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((-(Z.pow (2) (31))) <= (Z.shiftl 1 b)) ”

noncomputable def solver_safety_wit_22_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= 1) ”

noncomputable def solver_safety_wit_22_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (b <= 31) ”

noncomputable def solver_safety_wit_22_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= b) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ”
)

noncomputable def solver_safety_wit_24_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_24_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((-9223372036854775808) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> ((Z.lor x (Z.shiftl 1 b))))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((b + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b + 1)) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth 1 (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> ((Z.lor x (Z.shiftl 1 b))))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((b + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (b + 1)) ”

noncomputable def solver_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "b" ) )) # Int |-> (b))
  ** ((( &( "inv" ) )) # Int64 |-> ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (costs : (List (List Int))) (x : Int) (inv : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (tmp_p : Int) (costs : (List (List Int))) (x : Int) (inv : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "inv" ) )) # Int64 |-> (inv))
  ** (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  (intArray.mixed_full retval_2 n cells_2)
  ** (intArray.mixed_full retval n cells)
  ** (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "tmp" ) )) # Ptr |-> (retval_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p : Int, EX tmp_p : Int, EX a_cells : (List (Option Int)), EX tmp_cells : (List (Option Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells (0 : Int)) ”
  &&  (intArray.full input n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  TT && emp 
|--
  “ (InputCopyPrefix input_values cells (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (retval : Int) (cells : (List (Option Int))) (retval_2 : Int) (cells_2 : (List (Option Int))) ,
forall (PreH1 : (retval_2 ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells_2)) = n)) (PreH3 : (retval ≠ (0 : Int))) (PreH4 : (((@Zlength (Option Int)) (cells)) = n)) (PreH5 : (1 <= ((@Zlength Int) (input_values)))) (PreH6 : (((@Zlength Int) (input_values)) <= 300000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH8 : (n = ((@Zlength Int) (input_values)))) ,
  (InputCopyPrefix input_values cells (0 : Int))

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.mixed_full a_p n ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))
  ** (intArray.full input n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX a_cells_2 : (List (Option Int)), EX tmp_cells_2 : (List (Option Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells_2 (i + 1)) ”
  &&  (intArray.full input n input_values)
  ** (intArray.mixed_full a_p_2 n a_cells_2)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  TT && emp 
|--
  “ (InputCopyPrefix input_values ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)) (i + 1)) ” &&
  “ (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (InputCopyPrefix input_values ((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)) (i + 1))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (((@Zlength (Option Int)) (((@replace_Znth (Option Int)) (i) (((@Option.some Int) ((Znth i input_values (0 : Int))))) (a_cells)))) = n)

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.full input n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells : (List (List (Option Int))), EX zero_rows : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows)) = (0 : Int)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells (0 : Int)) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n input_values)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) (0 : Int) 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((0 : Int) * (sizeof(INT64) * 2))) (30 - (0 : Int)) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.mixed_full a_p n a_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
|--
  EX cost_cells : (List (List (Option Int))), EX zero_rows : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows)) = (0 : Int)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (0 : Int))) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells (0 : Int)) ”
  &&  (intArray.full a_p n input_values)
  ** (int64Array2.full ( &( "cost" ) ) (0 : Int) 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((0 : Int) * (sizeof(INT64) * 2))) (30 - (0 : Int)) 2)
)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = b) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 b) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n input_values)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
|--
  EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)), EX x : Int, EX x_2 : Int,
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = b) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 b) ”
  &&  ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> (x_2))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> (x))
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows_2)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
)

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH8 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH9 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH10 : (ZeroCostPrefix cost_cells b)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = (b + 1)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (b + 1))) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 (b + 1)) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n input_values)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) (b + 1) 2 zero_rows_2)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) (30 - (b + 1)) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (n = ((@Zlength Int) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH7 : ((0 : Int) <= b)) (PreH8 : (b < 30)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH11 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH12 : (ZeroCostPrefix cost_cells b)) ,
  (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2)
|--
  EX cost_cells_2 : (List (List (Option Int))), EX zero_rows_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (((@Zlength (List Int)) (zero_rows_2)) = (b + 1)) ” &&
  “ forall (row : Int), ((((0 : Int) <= row) ∧ (row < (b + 1))) -> (((((@Zlength Int) ((Znth row zero_rows_2 __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows_2 __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (ZeroCostPrefix cost_cells_2 (b + 1)) ”
  &&  (int64Array2.full ( &( "cost" ) ) (b + 1) 2 zero_rows_2)
  ** (int64Array2.undef_full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) (30 - (b + 1)) 2)
)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX tmp_cells_2 : (List (Option Int)), EX zero_costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ forall (b_2 : Int), ((((0 : Int) <= b_2) ∧ (b_2 < 30)) -> (((((@Zlength Int) ((Znth b_2 zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ (((30 * n) * n) <= 9223372036854775807) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p_2 ((@Zlength Int) (input_values)) tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (cost_cells : (List (List (Option Int)))) (zero_rows : (List (List Int))) (b : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= b)) (PreH7 : (b <= 30)) (PreH8 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH9 : (((@Zlength (List Int)) (zero_rows)) = b)) (PreH10 : forall (row : Int), ((((0 : Int) <= row) ∧ (row < b)) -> (((((@Zlength Int) ((Znth row zero_rows __default))) = 2) ∧ ((Znth (0 : Int) (Znth row zero_rows __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth row zero_rows __default) (0 : Int)) = (0 : Int))))) (PreH11 : (ZeroCostPrefix cost_cells b)) ,
  (intArray.full a_p n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 zero_rows)
  ** (int64Array2.undef_full (( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) (30 - b) 2)
|--
  EX tmp_cells_2 : (List (Option Int)), EX zero_costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ forall (b_2 : Int), ((((0 : Int) <= b_2) ∧ (b_2 < 30)) -> (((((@Zlength Int) ((Znth b_2 zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b_2 zero_costs __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ (((30 * n) * n) <= 9223372036854775807) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
)

noncomputable def solver_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (input_values)) after)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) scratch_after)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_after)
  ** (intArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 30) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 90000000000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs (0 : Int) (0 : Int) (0 : Int)) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n current)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  TT && emp 
|--
  “ (XorChoicePrefix input_values cost_after (0 : Int) (0 : Int) (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (scratch_after)) = n) ” &&
  “ (((@Zlength Int) (after)) = n) ”
  &&  emp
)

noncomputable def solver_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  (XorChoicePrefix input_values cost_after (0 : Int) (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (scratch_after : (List (Option Int))) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  (((@Zlength (Option Int)) (scratch_after)) = n)

noncomputable def solver_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) (after : (List Int)) (cost_after : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (SolveEffect input_values after zero_costs cost_after (0 : Int) n 29)) (PreH2 : (CostBound cost_after ((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))))) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i after (0 : Int))) ∧ ((Znth i after (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH8 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH9 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH10 : (CostBound zero_costs (0 : Int))) (PreH11 : (((30 * n) * n) <= 9223372036854775807)) (PreH12 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  (((@Zlength Int) (after)) = n)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < 30) ” &&
  “ ((0 : Int) <= inv) ” &&
  “ (inv <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < 1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 b inv x) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n current_2)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs_2)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs_2 __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs_2)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (b < 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (int64Array2.full ( &( "cost" ) ) 30 2 costs)
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= b) ” &&
  “ (b < 30) ” &&
  “ ((0 : Int) <= inv) ” &&
  “ (inv <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < 1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 b inv x) ”
  &&  (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs_2)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs_2 __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs_2 __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs_2)))
)

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= (Z.lor x (Z.shiftl 1 b))) ” &&
  “ ((Z.lor x (Z.shiftl 1 b)) < 1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth 1 (Znth b costs __default) (0 : Int))) (Z.lor x (Z.shiftl 1 b))) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n current_2)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : ((Znth 1 (Znth b costs __default) (0 : Int)) < (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH6 : (n = ((@Zlength Int) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : ((0 : Int) <= b)) (PreH10 : (b < 30)) (PreH11 : ((0 : Int) <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : ((0 : Int) <= x)) (PreH14 : (x < 1073741824)) (PreH15 : (((@Zlength Int) (current)) = n)) (PreH16 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x)) ,
  (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth 1 (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth 1 (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= (Z.lor x (Z.shiftl 1 b))) ” &&
  “ ((Z.lor x (Z.shiftl 1 b)) < 1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth 1 (Znth b costs __default) (0 : Int))) (Z.lor x (Z.shiftl 1 b))) ”
  &&  (int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
)

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b < 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX current_2 : (List Int), EX tmp_cells_2 : (List (Option Int)), EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < 1073741824) ” &&
  “ (((@Zlength Int) (current_2)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells_2)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current_2 (0 : Int))) ∧ ((Znth k current_2 (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) x) ”
  &&  (intArray.full input n input_values)
  ** (intArray.full a_p_2 n current_2)
  ** (intArray.mixed_full tmp_p_2 n tmp_cells_2)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth 1 (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH2 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) <= 9223372036854775807)) (PreH3 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH4 : ((Znth (0 : Int) (Znth b costs __default) (0 : Int)) >= (-9223372036854775808))) (PreH5 : ((Znth 1 (Znth b costs __default) (0 : Int)) >= (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) (PreH6 : (n = ((@Zlength Int) (input_values)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 300000)) (PreH9 : ((0 : Int) <= b)) (PreH10 : (b < 30)) (PreH11 : ((0 : Int) <= inv)) (PreH12 : (inv <= 90000000000)) (PreH13 : ((0 : Int) <= x)) (PreH14 : (x < 1073741824)) (PreH15 : (((@Zlength Int) (current)) = n)) (PreH16 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH17 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH18 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH19 : (XorChoicePrefix input_values costs b inv x)) ,
  (int64Array2.full ( &( "cost" ) ) b 2 ((@sublist (List Int)) ((0 : Int)) (b) (costs)))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) (Znth b costs __default) (0 : Int))))
  ** ((((( &( "cost" ) ) + (b * (sizeof(INT64) * 2))) + (1 * sizeof(INT64)))) # Int64 |-> ((Znth 1 (Znth b costs __default) (0 : Int))))
  ** (int64Array2.full (( &( "cost" ) ) + ((b + 1) * (sizeof(INT64) * 2))) ((30 - b) - 1) 2 ((@sublist (List Int)) ((b + 1)) (30) (costs)))
|--
  EX costs_2 : (List (List Int)),
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ ((0 : Int) <= (b + 1)) ” &&
  “ ((b + 1) <= 30) ” &&
  “ ((0 : Int) <= (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int)))) ” &&
  “ ((inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) <= 90000000000) ” &&
  “ ((0 : Int) <= x) ” &&
  “ (x < 1073741824) ” &&
  “ (((@Zlength Int) (current)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000))) ” &&
  “ (XorChoicePrefix input_values costs_2 (b + 1) (inv + (Znth (0 : Int) (Znth b costs __default) (0 : Int))) x) ”
  &&  (int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
)

noncomputable def solver_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p n current)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  EX a_p_2 : Int, EX tmp_p_2 : Int, EX costs_2 : (List (List Int)),
  “ ((0 : Int) <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (intArray.full input n input_values)
  ** (intArray.undef_full a_p_2 n)
  ** (intArray.undef_full tmp_p_2 n)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs_2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p_2))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p_2))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
) ∨
(
forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  emp
)

noncomputable def solver_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (n : Int) (current : (List Int)) (tmp_cells : (List (Option Int))) (costs : (List (List Int))) (b : Int) (inv : Int) (x : Int) ,
forall (PreH1 : (b >= 30)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : ((0 : Int) <= b)) (PreH6 : (b <= 30)) (PreH7 : ((0 : Int) <= inv)) (PreH8 : (inv <= 90000000000)) (PreH9 : ((0 : Int) <= x)) (PreH10 : (x < 1073741824)) (PreH11 : (((@Zlength Int) (current)) = n)) (PreH12 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k current (0 : Int))) ∧ ((Znth k current (0 : Int)) <= 1000000000)))) (PreH15 : (XorChoicePrefix input_values costs b inv x)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (costs : (List (List Int))) (x : Int) (inv : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))) ,
  (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # Ptr |-> ((0 : Int)))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  EX inv_2 : Int, EX x_2 : Int, EX cost_post : (List (List Int)),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv_2) (x_2))) ”
  &&  (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 cost_post)
  ** ((( &( "a" ) )) # Ptr |-> ((0 : Int)))
  ** ((( &( "tmp" ) )) # Ptr |-> ((0 : Int)))
  ** ((out_inv) # Int64 |-> (inv_2))
  ** ((out_x) # Int |-> (x_2))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (a_before : Int) (tmp_before : Int) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) ,
forall (PreH1 : (1 <= ((@Zlength Int) (input_values)))) (PreH2 : (((@Zlength Int) (input_values)) <= 300000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH4 : (n = ((@Zlength Int) (input_values)))) ,
  (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_before))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_before))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (1 <= ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength Int) (input_values)) <= 300000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (input_values))) ”
  &&  (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_before))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_before))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (tmp_before : Int) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (retval : Int) (cells : (List (Option Int))) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : (((@Zlength (Option Int)) (cells)) = n)) (PreH3 : (1 <= ((@Zlength Int) (input_values)))) (PreH4 : (((@Zlength Int) (input_values)) <= 300000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength Int) (input_values)))) ,
  (intArray.mixed_full retval n cells)
  ** (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_before))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((n * sizeof(INT)) = (n * sizeof(INT))) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ (((@Zlength (Option Int)) (cells)) = n) ” &&
  “ (1 <= ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength Int) (input_values)) <= 300000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (input_values))) ”
  &&  (intArray.mixed_full retval n cells)
  ** (intArray.full input n input_values)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (retval))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_before))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.full input n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells i) ”
  &&  (((input + (i * sizeof(INT)))) # Int |-> ((Znth i input_values (0 : Int))))
  ** (intArray.missing_i input i (0 : Int) n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (a_cells : (List (Option Int))) (tmp_cells : (List (Option Int))) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Int) (input_values)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= n)) (PreH8 : (((@Zlength (Option Int)) (a_cells)) = n)) (PreH9 : (((@Zlength (Option Int)) (tmp_cells)) = n)) (PreH10 : (InputCopyPrefix input_values a_cells i)) ,
  (intArray.full input n input_values)
  ** (intArray.mixed_full a_p n a_cells)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ (i < n) ” &&
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength (Option Int)) (a_cells)) = n) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = n) ” &&
  “ (InputCopyPrefix input_values a_cells i) ”
  &&  (((a_p + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.mixed_missing_i a_p i (0 : Int) n a_cells)
  ** (intArray.full input n input_values)
  ** (intArray.mixed_full tmp_p n tmp_cells)
  ** (int64Array2.undef_full ( &( "cost" ) ) 30 2)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)

noncomputable def solver_partial_solve_wit_5_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH5 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH6 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH7 : (CostBound zero_costs (0 : Int))) (PreH8 : (((30 * n) * n) <= 9223372036854775807)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ”
) ∨
(
forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (n = ((@Zlength Int) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH7 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH8 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH9 : (CostBound zero_costs (0 : Int))) (PreH10 : (((30 * n) * n) <= 9223372036854775807)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ”
)

noncomputable def solver_partial_solve_wit_5_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (n = ((@Zlength Int) (input_values)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH7 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH8 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH9 : (CostBound zero_costs (0 : Int))) (PreH10 : (((30 * n) * n) <= 9223372036854775807)) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  ((( &( "input" ) )) # Ptr |-> (input))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "out_inv" ) )) # Ptr |-> (out_inv))
  ** ((( &( "out_x" ) )) # Ptr |-> (out_x))
  ** (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ”

noncomputable def solver_partial_solve_wit_5_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (tmp_cells : (List (Option Int))) (zero_costs : (List (List Int))) ,
forall (__default : (List Int)),
forall (PreH1 : (n = ((@Zlength Int) (input_values)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values)))) (PreH5 : (((@Zlength (List Int)) (zero_costs)) = 30)) (PreH6 : forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int))))) (PreH7 : (CostBound zero_costs (0 : Int))) (PreH8 : (((30 * n) * n) <= 9223372036854775807)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000)))) ,
  (intArray.full input n input_values)
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength Int) (input_values)) <= 300000) ” &&
  “ ((-1) <= 29) ” &&
  “ (29 < 30) ” &&
  “ (((@Zlength Int) (input_values)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + (((29 + 1) * (n - (0 : Int))) * (n - (0 : Int)))) <= 9223372036854775807) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((0 : Int) <= (Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)))) ∧ ((0 : Int) <= (Znth 1 (Znth b zero_costs __default) (0 : Int))))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth i input_values (0 : Int))) ∧ ((Znth i input_values (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength Int) (input_values))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 300000) ” &&
  “ (((@Zlength (Option Int)) (tmp_cells)) = ((@Zlength Int) (input_values))) ” &&
  “ (((@Zlength (List Int)) (zero_costs)) = 30) ” &&
  “ forall (b : Int), ((((0 : Int) <= b) ∧ (b < 30)) -> (((((@Zlength Int) ((Znth b zero_costs __default))) = 2) ∧ ((Znth (0 : Int) (Znth b zero_costs __default) (0 : Int)) = (0 : Int))) ∧ ((Znth 1 (Znth b zero_costs __default) (0 : Int)) = (0 : Int)))) ” &&
  “ (CostBound zero_costs (0 : Int)) ” &&
  “ (((30 * n) * n) <= 9223372036854775807) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) (input_values)))) -> (((0 : Int) <= (Znth k input_values (0 : Int))) ∧ ((Znth k input_values (0 : Int)) <= 1000000000))) ”
  &&  ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** (intArray.full a_p ((@Zlength Int) (input_values)) input_values)
  ** (intArray.mixed_full tmp_p ((@Zlength Int) (input_values)) tmp_cells)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 zero_costs)
  ** (intArray.full input n input_values)
  ** ((out_inv) # Int64 |->_)
  ** ((out_x) # Int |->_)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  solver_partial_solve_wit_5_pure (programVariables := programVariables) -> solver_partial_solve_wit_5_aux (programVariables := programVariables)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (costs : (List (List Int))) (x : Int) (inv : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))) ,
  (intArray.full input n input_values)
  ** (intArray.undef_full a_p n)
  ** (intArray.undef_full tmp_p n)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (intArray.undef_full a_p n)
  ** (intArray.full input n input_values)
  ** (intArray.undef_full tmp_p n)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (input_values : (List Int)) (input : Int) (n : Int) (out_inv : Int) (out_x : Int) (a_p : Int) (tmp_p : Int) (costs : (List (List Int))) (x : Int) (inv : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x)))) ,
  (intArray.full input n input_values)
  ** (intArray.undef_full tmp_p n)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.Spec  input_values ((@Prod.mk Int Int) (inv) (x))) ”
  &&  (intArray.undef_full tmp_p n)
  ** (intArray.full input n input_values)
  ** (int64Array2.full ( &( "cost" ) ) 30 2 costs)
  ** ((( &( "a" ) )) # Ptr |-> (a_p))
  ** ((( &( "tmp" ) )) # Ptr |-> (tmp_p))
  ** ((out_inv) # Int64 |-> (inv))
  ** ((out_x) # Int |-> (x))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solve_safety_wit_1 : solve_safety_wit_1 (programVariables := programVariables)
  proof_of_solve_safety_wit_2 : solve_safety_wit_2 (programVariables := programVariables)
  proof_of_solve_safety_wit_3 : solve_safety_wit_3 (programVariables := programVariables)
  proof_of_solve_safety_wit_4 : solve_safety_wit_4 (programVariables := programVariables)
  proof_of_solve_safety_wit_5 : solve_safety_wit_5 (programVariables := programVariables)
  proof_of_solve_safety_wit_6 : solve_safety_wit_6 (programVariables := programVariables)
  proof_of_solve_safety_wit_7 : solve_safety_wit_7 (programVariables := programVariables)
  proof_of_solve_safety_wit_8 : solve_safety_wit_8 (programVariables := programVariables)
  proof_of_solve_safety_wit_10 : solve_safety_wit_10 (programVariables := programVariables)
  proof_of_solve_safety_wit_11 : solve_safety_wit_11 (programVariables := programVariables)
  proof_of_solve_safety_wit_12 : solve_safety_wit_12 (programVariables := programVariables)
  proof_of_solve_safety_wit_14 : solve_safety_wit_14 (programVariables := programVariables)
  proof_of_solve_safety_wit_15 : solve_safety_wit_15 (programVariables := programVariables)
  proof_of_solve_safety_wit_16 : solve_safety_wit_16 (programVariables := programVariables)
  proof_of_solve_safety_wit_17 : solve_safety_wit_17 (programVariables := programVariables)
  proof_of_solve_safety_wit_18 : solve_safety_wit_18 (programVariables := programVariables)
  proof_of_solve_safety_wit_19 : solve_safety_wit_19 (programVariables := programVariables)
  proof_of_solve_safety_wit_20 : solve_safety_wit_20 (programVariables := programVariables)
  proof_of_solve_safety_wit_21 : solve_safety_wit_21 (programVariables := programVariables)
  proof_of_solve_safety_wit_22 : solve_safety_wit_22 (programVariables := programVariables)
  proof_of_solve_safety_wit_23 : solve_safety_wit_23 (programVariables := programVariables)
  proof_of_solve_safety_wit_24 : solve_safety_wit_24 (programVariables := programVariables)
  proof_of_solve_safety_wit_25 : solve_safety_wit_25 (programVariables := programVariables)
  proof_of_solve_safety_wit_26 : solve_safety_wit_26 (programVariables := programVariables)
  proof_of_solve_safety_wit_27 : solve_safety_wit_27 (programVariables := programVariables)
  proof_of_solve_safety_wit_28 : solve_safety_wit_28 (programVariables := programVariables)
  proof_of_solve_safety_wit_29 : solve_safety_wit_29 (programVariables := programVariables)
  proof_of_solve_safety_wit_30 : solve_safety_wit_30 (programVariables := programVariables)
  proof_of_solve_safety_wit_31 : solve_safety_wit_31 (programVariables := programVariables)
  proof_of_solve_safety_wit_32 : solve_safety_wit_32 (programVariables := programVariables)
  proof_of_solve_safety_wit_33 : solve_safety_wit_33 (programVariables := programVariables)
  proof_of_solve_safety_wit_34 : solve_safety_wit_34 (programVariables := programVariables)
  proof_of_solve_safety_wit_35 : solve_safety_wit_35 (programVariables := programVariables)
  proof_of_solve_safety_wit_36 : solve_safety_wit_36 (programVariables := programVariables)
  proof_of_solve_safety_wit_37 : solve_safety_wit_37 (programVariables := programVariables)
  proof_of_solve_safety_wit_38 : solve_safety_wit_38 (programVariables := programVariables)
  proof_of_solve_safety_wit_39 : solve_safety_wit_39 (programVariables := programVariables)
  proof_of_solve_safety_wit_40 : solve_safety_wit_40 (programVariables := programVariables)
  proof_of_solve_safety_wit_41 : solve_safety_wit_41 (programVariables := programVariables)
  proof_of_solve_safety_wit_42 : solve_safety_wit_42 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_1 : solve_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_2 : solve_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_3 : solve_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_4 : solve_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_5 : solve_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_6 : solve_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_7 : solve_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_8 : solve_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_9 : solve_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_10 : solve_partial_solve_wit_10 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_safety_wit_29 : solver_safety_wit_29 (programVariables := programVariables)
  proof_of_solver_safety_wit_30 : solver_safety_wit_30 (programVariables := programVariables)
  proof_of_solver_safety_wit_31 : solver_safety_wit_31 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solve_safety_wit_9 : solve_safety_wit_9 (programVariables := programVariables)
  proof_of_solve_safety_wit_13 : solve_safety_wit_13 (programVariables := programVariables)
  proof_of_solve_entail_wit_1 : solve_entail_wit_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_2_1 : solve_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_2_2 : solve_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_3 : solve_entail_wit_3 (programVariables := programVariables)
  proof_of_solve_entail_wit_4_1 : solve_entail_wit_4_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_4_2 : solve_entail_wit_4_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_5 : solve_entail_wit_5 (programVariables := programVariables)
  proof_of_solve_entail_wit_6 : solve_entail_wit_6 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_1 : solve_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solve_entail_wit_7_2 : solve_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solve_entail_wit_8 : solve_entail_wit_8 (programVariables := programVariables)
  proof_of_solve_entail_wit_9 : solve_entail_wit_9 (programVariables := programVariables)
  proof_of_solve_entail_wit_10 : solve_entail_wit_10 (programVariables := programVariables)
  proof_of_solve_entail_wit_11 : solve_entail_wit_11 (programVariables := programVariables)
  proof_of_solve_entail_wit_12 : solve_entail_wit_12 (programVariables := programVariables)
  proof_of_solve_return_wit_1 : solve_return_wit_1 (programVariables := programVariables)
  proof_of_solve_return_wit_2 : solve_return_wit_2 (programVariables := programVariables)
  proof_of_solve_return_wit_3 : solve_return_wit_3 (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_9_pure : solve_partial_solve_wit_9_pure (programVariables := programVariables)
  proof_of_solve_partial_solve_wit_10_pure : solve_partial_solve_wit_10_pure (programVariables := programVariables)
  proof_of_solver_safety_wit_20 : solver_safety_wit_20 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_7 : solver_entail_wit_7 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_10 : solver_entail_wit_10 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5_pure : solver_partial_solve_wit_5_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_goal
