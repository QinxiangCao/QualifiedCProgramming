import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P026_2000D_right_left_wrong_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.undef_full pre (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.undef_full pre (n + 1))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.undef_seg pre 1 (n + 1))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
  ** (intArray.full a n values)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int)))) ”
)

noncomputable def solver_safety_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ ((-9223372036854775808) <= ((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int)))) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  ((( &( "score" ) )) # Int64 |->_)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "score" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def solver_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  ((( &( "r" ) )) # Int |->_)
  ** ((( &( "l" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "score" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  ((( &( "l" ) )) # Int |->_)
  ** ((( &( "score" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (76 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 76) ”

noncomputable def solver_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + 1)) ”

noncomputable def solver_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (82 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 82) ”

noncomputable def solver_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def solver_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (l >= r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ False ”

noncomputable def solver_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ False ”

noncomputable def solver_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
)

noncomputable def solver_safety_wit_21_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_21_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ ((-9223372036854775808) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”

noncomputable def solver_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ (((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) ”
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ (((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) ”
)

noncomputable def solver_safety_wit_22_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ (((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_22_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
|--
  “ ((-9223372036854775808) <= ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) ”

noncomputable def solver_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def solver_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> (score))
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))))
  ** (intArray.full a n values)
|--
  “ ((l + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (l + 1)) ”

noncomputable def solver_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> (l))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> ((l + 1)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))))
  ** (intArray.full a n values)
|--
  “ ((r - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r - 1)) ”

noncomputable def solver_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** ((( &( "a" ) )) # Ptr |-> (a))
  ** ((( &( "s" ) )) # Ptr |-> (s))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "pre" ) )) # Ptr |-> (pre))
  ** ((( &( "l" ) )) # Int |-> ((l + 1)))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "score" ) )) # Int64 |-> ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))))
  ** (intArray.full a n values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
  ** (int64Array.undef_seg pre 1 (n + 1))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
|--
  EX «prefix» : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
  ** (int64Array.undef_seg pre ((0 : Int) + 1) (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) ,
forall (PreH1 : ((0 : Int) <= 9223372036854775807)) (PreH2 : ((0 : Int) >= (-9223372036854775808))) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH6 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) ,
  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((0 : Int)))
|--
  EX «prefix» : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = ((0 : Int) + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (int64Array.seg pre (0 : Int) ((0 : Int) + 1) «prefix»)
)

noncomputable def solver_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (int64Array.seg pre (0 : Int) ((i + 1) + 1) («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))
  ** (int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (((@Zlength Int) (prefix_2)) = ((i + 1) + 1)) ” &&
  “ (PrefixSumsPrefix values prefix_2) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) ((i + 1) + 1) prefix_2)
  ** (int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  TT && emp 
|--
  “ (PrefixSumsPrefix values («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((«prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))) = ((i + 1) + 1)) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (PrefixSumsPrefix values («prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))

noncomputable def solver_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (((@Zlength Int) ((«prefix» ++ (((Znth (i - (0 : Int)) «prefix» (0 : Int)) + (Znth i values (0 : Int))) :: (@List.nil Int))))) = ((i + 1) + 1))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  TT && emp 
|--
  “ (PrefixSums values «prefix») ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (PrefixSums values «prefix»)

noncomputable def solver_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ ((0 : Int) <= ((n - 1) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (0 : Int) (n - 1) (0 : Int)) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (0 : Int) (n - 1) (0 : Int)) ”
  &&  emp
)

noncomputable def solver_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) (PreH7 : (PrefixSums values «prefix»)) ,
  (GreedyProgress values directions (0 : Int) (n - 1) (0 : Int))

noncomputable def solver_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)

noncomputable def solver_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (l + 1)) ” &&
  “ ((l + 1) < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ ((l + 1) <= r) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (l + 1) r score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1) r score) ”
  &&  emp
)

noncomputable def solver_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) ≠ 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (GreedyProgress values directions (l + 1) r score)

noncomputable def solver_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((l < r) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)

noncomputable def solver_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth l directions (0 : Int)) = 76)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((l < r) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)

noncomputable def solver_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) < n) ” &&
  “ (l <= (r - 1)) ” &&
  “ ((l < (r - 1)) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l (r - 1) score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions l (r - 1) score) ”
  &&  emp
)

noncomputable def solver_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : ((Znth r directions (0 : Int)) ≠ 82)) (PreH2 : (l < r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (GreedyProgress values directions l (r - 1) score)

noncomputable def solver_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (intArray.full a n values)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= (l + 1)) ” &&
  “ ((l + 1) < n) ” &&
  “ ((0 : Int) <= (r - 1)) ” &&
  “ ((r - 1) < n) ” &&
  “ ((l + 1) <= ((r - 1) + 1)) ” &&
  “ ((0 : Int) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ” &&
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 2000000000000000) ” &&
  “ (GreedyProgress values directions (l + 1) (r - 1) (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  TT && emp 
|--
  “ (GreedyProgress values directions (l + 1) (r - 1) (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ” &&
  “ ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 2000000000000000) ” &&
  “ ((0 : Int) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (GreedyProgress values directions (l + 1) (r - 1) (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))))

noncomputable def solver_entail_wit_9_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  ((score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))) <= 2000000000000000)

noncomputable def solver_entail_wit_9_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  ((0 : Int) <= (score + ((Znth (r + 1) «prefix» (0 : Int)) - (Znth l «prefix» (0 : Int)))))

noncomputable def solver_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (l >= r)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH7 : (n = ((@Zlength Int) (values)))) (PreH8 : (((@Zlength Int) (directions)) = n)) (PreH9 : (PrefixSums values «prefix»)) (PreH10 : ((0 : Int) <= l)) (PreH11 : (l < n)) (PreH12 : ((0 : Int) <= r)) (PreH13 : (r < n)) (PreH14 : (l <= r)) (PreH15 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH16 : ((0 : Int) <= score)) (PreH17 : (score <= 2000000000000000)) (PreH18 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  EX prefix_2 : (List Int),
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values prefix_2) ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= (r + 1)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) prefix_2)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.Spec  values directions score) ”
  &&  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full_shape pre (n + 1))
) ∨
(
forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.Spec  values directions score) ”
  &&  (int64Array.full_shape pre (n + 1))
)

noncomputable def solver_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_lib.Spec  values directions score) ”

noncomputable def solver_return_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l >= r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= (r + 1))) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
|--
  (int64Array.full_shape pre (n + 1))

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) ,
forall (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000)))) (PreH4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82)))) (PreH5 : (n = ((@Zlength Int) (values)))) (PreH6 : (((@Zlength Int) (directions)) = n)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.undef_full pre (n + 1))
|--
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> ((1 <= (Znth i values (0 : Int))) ∧ ((Znth i values (0 : Int)) <= 100000))) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((Znth i directions (0 : Int)) = 76) ∨ ((Znth i directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ”
  &&  (((pre + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pre 1 (n + 1))
  ** (intArray.full a n values)
  ** (charArray.full s n directions)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (((pre + (i * sizeof(INT64)))) # Int64 |-> ((Znth (i - (0 : Int)) «prefix» (0 : Int))))
  ** (int64Array.missing_i pre i (0 : Int) (i + 1) «prefix»)
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (((a + (i * sizeof(INT)))) # Int |-> ((Znth i values (0 : Int))))
  ** (intArray.missing_i a i (0 : Int) n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : (((@Zlength Int) («prefix»)) = (i + 1))) (PreH11 : (PrefixSumsPrefix values «prefix»)) ,
  (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (int64Array.undef_seg pre (i + 1) (n + 1))
|--
  “ (i < n) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (((@Zlength Int) («prefix»)) = (i + 1)) ” &&
  “ (PrefixSumsPrefix values «prefix») ”
  &&  (((pre + ((i + 1) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.undef_seg pre ((i + 1) + 1) (n + 1))
  ** (intArray.full a n values)
  ** (int64Array.seg pre (0 : Int) (i + 1) «prefix»)
  ** (charArray.full s n directions)

noncomputable def solver_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((0 : Int) <= score)) (PreH15 : (score <= 2000000000000000)) (PreH16 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (l < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values «prefix») ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (((s + (l * sizeof(CHAR)))) # Char |-> ((Znth l directions (0 : Int))))
  ** (charArray.missing_i s l (0 : Int) n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)

noncomputable def solver_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH6 : (n = ((@Zlength Int) (values)))) (PreH7 : (((@Zlength Int) (directions)) = n)) (PreH8 : (PrefixSums values «prefix»)) (PreH9 : ((0 : Int) <= l)) (PreH10 : (l < n)) (PreH11 : ((0 : Int) <= r)) (PreH12 : (r < n)) (PreH13 : (l <= r)) (PreH14 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH15 : ((0 : Int) <= score)) (PreH16 : (score <= 2000000000000000)) (PreH17 : (GreedyProgress values directions l r score)) ,
  (intArray.full a n values)
  ** (charArray.full s n directions)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (l < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values «prefix») ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((l < r) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (((s + (r * sizeof(CHAR)))) # Char |-> ((Znth r directions (0 : Int))))
  ** (charArray.missing_i s r (0 : Int) n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)

noncomputable def solver_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (charArray.full s n directions)
  ** (intArray.full a n values)
  ** (int64Array.full pre (n + 1) «prefix»)
|--
  “ (l < r) ” &&
  “ ((Znth r directions (0 : Int)) = 82) ” &&
  “ (l < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values «prefix») ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((l < r) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (((pre + ((r + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (r + 1) «prefix» (0 : Int))))
  ** (int64Array.missing_i pre (r + 1) (0 : Int) (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (intArray.full a n values)

noncomputable def solver_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (values : (List Int)) (directions : (List Int)) (a : Int) (s : Int) (n : Int) (pre : Int) («prefix» : (List Int)) (l : Int) (r : Int) (score : Int) ,
forall (PreH1 : (l < r)) (PreH2 : ((Znth r directions (0 : Int)) = 82)) (PreH3 : (l < r)) (PreH4 : (2 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000)))) (PreH7 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82)))) (PreH8 : (n = ((@Zlength Int) (values)))) (PreH9 : (((@Zlength Int) (directions)) = n)) (PreH10 : (PrefixSums values «prefix»)) (PreH11 : ((0 : Int) <= l)) (PreH12 : (l < n)) (PreH13 : ((0 : Int) <= r)) (PreH14 : (r < n)) (PreH15 : (l <= r)) (PreH16 : ((l < r) -> ((Znth l directions (0 : Int)) = 76))) (PreH17 : ((0 : Int) <= score)) (PreH18 : (score <= 2000000000000000)) (PreH19 : (GreedyProgress values directions l r score)) ,
  (int64Array.full pre (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (intArray.full a n values)
|--
  “ (l < r) ” &&
  “ ((Znth r directions (0 : Int)) = 82) ” &&
  “ (l < r) ” &&
  “ (2 <= n) ” &&
  “ (n <= 200000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> ((1 <= (Znth k values (0 : Int))) ∧ ((Znth k values (0 : Int)) <= 100000))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < n)) -> (((Znth k directions (0 : Int)) = 76) ∨ ((Znth k directions (0 : Int)) = 82))) ” &&
  “ (n = ((@Zlength Int) (values))) ” &&
  “ (((@Zlength Int) (directions)) = n) ” &&
  “ (PrefixSums values «prefix») ” &&
  “ ((0 : Int) <= l) ” &&
  “ (l < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < n) ” &&
  “ (l <= r) ” &&
  “ ((l < r) -> ((Znth l directions (0 : Int)) = 76)) ” &&
  “ ((0 : Int) <= score) ” &&
  “ (score <= 2000000000000000) ” &&
  “ (GreedyProgress values directions l r score) ”
  &&  (((pre + (l * sizeof(INT64)))) # Int64 |-> ((Znth l «prefix» (0 : Int))))
  ** (int64Array.missing_i pre l (0 : Int) (n + 1) «prefix»)
  ** (charArray.full s n directions)
  ** (intArray.full a n values)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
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
  proof_of_solver_safety_wit_23 : solver_safety_wit_23 (programVariables := programVariables)
  proof_of_solver_safety_wit_24 : solver_safety_wit_24 (programVariables := programVariables)
  proof_of_solver_safety_wit_25 : solver_safety_wit_25 (programVariables := programVariables)
  proof_of_solver_safety_wit_26 : solver_safety_wit_26 (programVariables := programVariables)
  proof_of_solver_safety_wit_27 : solver_safety_wit_27 (programVariables := programVariables)
  proof_of_solver_safety_wit_28 : solver_safety_wit_28 (programVariables := programVariables)
  proof_of_solver_entail_wit_5 : solver_entail_wit_5 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_21 : solver_safety_wit_21 (programVariables := programVariables)
  proof_of_solver_safety_wit_22 : solver_safety_wit_22 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2 : solver_entail_wit_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)
  proof_of_solver_entail_wit_4 : solver_entail_wit_4 (programVariables := programVariables)
  proof_of_solver_entail_wit_6 : solver_entail_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_8 : solver_entail_wit_8 (programVariables := programVariables)
  proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P026_2000D_right_left_wrong_goal
